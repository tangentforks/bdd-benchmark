#include <algorithm>
#include <cassert>
#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <functional>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <vector>

#include "../common/adapter.h"

#include <bex.h>

// BEX_MODE selects how bex is invoked from the bdd-benchmark adapter:
//   "bdd"  - call bex_bdd_* directly (bottom-up construction). DEFAULT.
//   "sub"  - build an AST via bex_ast_*, then bex_subsolve to BDD.
//   "swap" - build an AST via bex_ast_*, then bex_swapsolve to BDD.
//
// In the "sub" and "swap" modes a handle is either an AST node or a native BDD
// node. Quantification, relational products and satisfying assignments have no
// AST form, so their results are always native BDDs. The two kinds of nodes live
// in different storage and must never be mixed: bex_is_ast tells them apart.
//  - A Boolean operation stays in the AST only if no operand is a native BDD.
//    Otherwise it converts its operands and runs on the BDD.
//  - Everything else goes through _as_bdd, which keeps native BDDs as they are.
enum class bex_mode { BDD, SUB, SWAP };
inline bex_mode get_bex_mode() {
  const char* m = std::getenv("BEX_MODE");
  if (!m) return bex_mode::BDD;
  std::string s(m);
  if (s == "sub")  return bex_mode::SUB;
  if (s == "swap") return bex_mode::SWAP;
  return bex_mode::BDD;
}

class bex_bdd_adapter;

// Global adapter pointer for operators (definition)
thread_local bex_bdd_adapter* g_bex_adapter = nullptr;

class bex_bdd_adapter
{
public:
  static constexpr std::string_view name = "Bex";
  static constexpr std::string_view dd   = "BDD";

  static constexpr bool needs_extend     = false;
  static constexpr bool needs_frame_rule = true;

  static constexpr bool complement_edges = true;

  using dd_t         = bex_nid_t;
  using build_node_t = bex_nid_t;

private:
  const int _varcount;
  bex_ast_t* _ast;
  bex_bdd_t* _bdd;
  bex_swap_t* _swap;
  bex_nid_t _latest_build;
  bex_mode _mode;
  // Solved AST nodes, by the nid without its inversion.
  std::unordered_map<uint64_t, bex_nid_t> _ast_to_bdd_cache;
  std::unordered_map<uint64_t, bex_nid_t> _ast_to_count_cache;

  std::vector<bex_vid_t> _relnext_vars;
  std::vector<bex_vid_t> _relnext_from;
  std::vector<bex_nid_t> _relnext_to;

  std::vector<bex_vid_t> _relprev_vars;
  std::vector<bex_vid_t> _relprev_from;
  std::vector<bex_nid_t> _relprev_to;

  // Init and Deinit
public:
  bex_bdd_adapter(int varcount)
    : _varcount(varcount)
    , _ast(bex_ast_new())
    , _bdd(bex_bdd_new())
    , _swap(bex_swap_new())
    , _latest_build(bex_bot())
    , _mode(get_bex_mode())
  {
    // Direct single-threaded ITE recursion is much faster than swarm
    // dispatch for bottom-up bdd-benchmark workloads.
    bex_bdd_set_direct_ite(_bdd, true);
  }

  ~bex_bdd_adapter() {
    bex_ast_free(_ast);
    bex_bdd_free(_bdd);
    bex_swap_free(_swap);
  }

  template <typename F>
  int
  run(const F& f)
  {
    g_bex_adapter = this;
    int result = f();
    g_bex_adapter = nullptr;
    return result;
  }

  // BDD Operations
  inline bex_nid_t
  top()
  {
    return bex_top();
  }

  inline bex_nid_t
  bot()
  {
    return bex_bot();
  }

  inline bex_nid_t
  ithvar(uint32_t label)
  {
    bex_vid_t vid = { label };
    return bex_ithvar(vid);
  }

  inline bex_nid_t
  nithvar(uint32_t label)
  {
    bex_vid_t vid = { label };
    return bex_not(bex_ithvar(vid));
  }

  template <typename IT>
  inline bex_nid_t
  cube(IT rbegin, IT rend)
  {
    bex_nid_t res = top();
    while (rbegin != rend) { res = apply_and(res, ithvar(*(rbegin++))); }
    return res;
  }

  inline bex_nid_t
  cube(const std::function<bool(int)>& pred)
  {
    bex_nid_t res = top();
    for (int i = _varcount - 1; 0 <= i; --i) {
      if (pred(i)) { res = apply_and(res, ithvar(static_cast<uint32_t>(i))); }
    }
    return res;
  }

  inline bex_nid_t
  apply_and(const bex_nid_t& f, const bex_nid_t& g)
  {
    return _use_ast(f, g) ? bex_ast_and(_ast, f, g)
                          : bex_bdd_and(_bdd, _as_bdd(f), _as_bdd(g));
  }

  inline bex_nid_t
  apply_or(const bex_nid_t& f, const bex_nid_t& g)
  {
    return _use_ast(f, g) ? bex_ast_or(_ast, f, g)
                          : bex_bdd_or(_bdd, _as_bdd(f), _as_bdd(g));
  }

  inline bex_nid_t
  apply_xor(const bex_nid_t& f, const bex_nid_t& g)
  {
    return _use_ast(f, g) ? bex_ast_xor(_ast, f, g)
                          : bex_bdd_xor(_bdd, _as_bdd(f), _as_bdd(g));
  }

  inline bex_nid_t
  apply_not(const bex_nid_t& f)
  {
    return bex_not(f);
  }

  inline bex_nid_t
  apply_imp(const bex_nid_t& f, const bex_nid_t& g)
  {
    // IMPLICATION: f -> g is equivalent to ~f | g
    return apply_or(apply_not(f), g);
  }

  inline bex_nid_t
  apply_diff(const bex_nid_t& f, const bex_nid_t& g)
  {
    // DIFFERENCE: f & ~g
    return apply_and(f, apply_not(g));
  }

  inline bex_nid_t
  apply_xnor(const bex_nid_t& f, const bex_nid_t& g)
  {
    // XNOR: ~(f XOR g) = NOT XOR
    return apply_not(apply_xor(f, g));
  }

  // Whether 'f' and 'g' are the same function. Equal handles are the same function
  // but the converse does not hold: AST nodes are not canonical and Bex may store a
  // small function both as a BDD node and as a truth table inside of the handle.
  // Constants are canonical in the BDD, so the XOR is 'bot' only for equal functions.
  inline bool
  equal(const bex_nid_t& f, const bex_nid_t& g)
  {
    if (f.nid == g.nid) { return true; }
    const bex_nid_t f_bdd = _as_bdd(f);
    const bex_nid_t g_bdd = _as_bdd(g);
    if (bex_is_lit(f_bdd) && bex_is_lit(g_bdd)) { return f_bdd.nid == g_bdd.nid; }
    if (bex_is_const(f_bdd) || bex_is_const(g_bdd)) { return false; }
    return bex_bdd_xor(_bdd, f_bdd, g_bdd).nid == bex_bot().nid;
  }

private:
  // Whether a Boolean operation on these operands is to be built in the AST.
  template <typename... Nids>
  inline bool
  _use_ast(const Nids&... fs) const
  {
    return _mode != bex_mode::BDD && ((bex_is_ast(fs) || bex_is_lit(fs)) && ...);
  }

  // Solve an AST node with 'solver', unless the result is in 'cache'. The solvers
  // ignore the inversion of the root, so solve it without and invert the result.
  template <typename Solver>
  inline bex_nid_t
  _solve(const bex_nid_t& f, std::unordered_map<uint64_t, bex_nid_t>& cache, const Solver& solver)
  {
    // The inversion is the most significant bit of the nid.
    const bex_nid_t neg = bex_not(f);
    const bool inverted = neg.nid < f.nid;
    const bex_nid_t raw = inverted ? neg : f;

    auto it = cache.find(raw.nid);
    if (it == cache.end()) { it = cache.emplace(raw.nid, solver(raw)).first; }
    return inverted ? bex_not(it->second) : it->second;
  }

  // The native BDD of a handle. AST nodes are converted (once) with the subsolver,
  // also in SWAP mode: bex_swap_copy_to_bdd renames the variables by their level in
  // the swap solver, so its result cannot be combined with any other BDD.
  inline bex_nid_t
  _as_bdd(const bex_nid_t& f)
  {
    if (!bex_is_ast(f)) { return f; }
    return _solve(f, _ast_to_bdd_cache, [this](const bex_nid_t& n) {
      return bex_subsolve(_ast, _bdd, n);
    });
  }

  // A BDD with the size and the number of solutions of 'f', but possibly with other
  // variables. This is where SWAP mode uses the swap solver.
  inline bex_nid_t
  _as_countable_bdd(const bex_nid_t& f)
  {
    if (_mode != bex_mode::SWAP || !bex_is_ast(f)) { return _as_bdd(f); }
    return _solve(f, _ast_to_count_cache, [this](const bex_nid_t& n) {
      return bex_swap_copy_to_bdd(_swap, _bdd, bex_swapsolve(_ast, _swap, n));
    });
  }

public:
  inline uint64_t
  nodecount(const bex_nid_t& f)
  {
    if (f.nid == bex_top().nid) return 1;
    if (f.nid == bex_bot().nid) return 1;
    return bex_bdd_node_count(_bdd, _as_countable_bdd(f));
  }

  inline uint64_t
  satcount(const bex_nid_t& f)
  {
    return satcount(f, static_cast<size_t>(_varcount));
  }

  inline uint64_t
  satcount(const bex_nid_t& f, const size_t vc)
  {
    return bex_bdd_solution_count_for_vars(_bdd, _as_countable_bdd(f), vc);
  }

  inline size_t
  allocated_nodes()
  {
    return bex_bdd_len(_bdd);
  }

  void
  print_dot(const bex_nid_t& f, const std::string& filename)
  {
    if (!bex_bdd_save_dot(_bdd, _as_bdd(f), filename.c_str())) {
      std::cerr << "bex_bdd_adapter failed to write dot file: " << filename << std::endl;
    }
  }

  void
  save(const bex_nid_t&, const std::string&)
  {
    std::cerr << "bex_bdd_adapter does not yet support BDD export" << std::endl;
  }

  bex_nid_t
  load(const std::string&)
  {
    std::cerr << "bex_bdd_adapter does not yet support BDD import" << std::endl;
    return bot();
  }

  // BDD Build Operations
public:
  inline bex_nid_t
  build_node(const bool value)
  {
    const bex_nid_t res = value ? top() : bot();
    if (_latest_build.nid == bot().nid) { _latest_build = res; }
    return res;
  }

  inline bex_nid_t
  build_node(const uint32_t label,
             const bex_nid_t& low,
             const bex_nid_t& high)
  {
    return _latest_build = apply_ite(ithvar(label), high, low);
  }

  inline bex_nid_t
  build()
  {
    const bex_nid_t res = _latest_build;
    _latest_build       = bot(); // <-- Reset, such that the next build may be a constant
    return res;
  }

  inline bex_nid_t
  apply_ite(const bex_nid_t& i, const bex_nid_t& t, const bex_nid_t& e)
  {
    return _use_ast(i, t, e) ? bex_ast_ite(_ast, i, t, e)
                             : bex_bdd_ite(_bdd, _as_bdd(i), _as_bdd(t), _as_bdd(e));
  }

  inline bex_nid_t
  ite(const bex_nid_t& i, const bex_nid_t& t, const bex_nid_t& e)
  {
    return apply_ite(i, t, e);
  }

  // Conversion methods
  inline bex_nid_t
  ast_to_bdd_subsolver(const bex_nid_t& n)
  {
    return bex_subsolve(_ast, _bdd, n);
  }

  inline bex_nid_t
  ast_to_bdd_swapsolver(const bex_nid_t& n)
  {
    return bex_swapsolve(_ast, _swap, n);
  }

  // Quantification
  inline bex_nid_t
  exists(const bex_nid_t& f, int label)
  {
    bex_vid_t v = { static_cast<uint32_t>(label) };
    return bex_bdd_exists(_bdd, _as_bdd(f), &v, 1);
  }

  template <typename F>
  inline bex_nid_t
  exists(const bex_nid_t& f, F&& predicate)
  {
    std::vector<bex_vid_t> vars;
    for (int i = 0; i < _varcount; ++i) {
      if (predicate(i)) { vars.push_back(bex_vid_t{ static_cast<uint32_t>(i) }); }
    }
    return bex_bdd_exists(_bdd, _as_bdd(f), vars.data(), vars.size());
  }

  template <typename IT>
  inline bex_nid_t
  exists(const bex_nid_t& f, IT rbegin, IT rend)
  {
    std::vector<bex_vid_t> vars;
    while (rbegin != rend) {
      vars.push_back(bex_vid_t{ static_cast<uint32_t>(*(rbegin++)) });
    }
    return bex_bdd_exists(_bdd, _as_bdd(f), vars.data(), vars.size());
  }

  inline bex_nid_t
  forall(const bex_nid_t& f, int label)
  {
    bex_vid_t v = { static_cast<uint32_t>(label) };
    return bex_bdd_forall(_bdd, _as_bdd(f), &v, 1);
  }

  template <typename F>
  inline bex_nid_t
  forall(const bex_nid_t& f, F&& predicate)
  {
    std::vector<bex_vid_t> vars;
    for (int i = 0; i < _varcount; ++i) {
      if (predicate(i)) { vars.push_back(bex_vid_t{ static_cast<uint32_t>(i) }); }
    }
    return bex_bdd_forall(_bdd, _as_bdd(f), vars.data(), vars.size());
  }

  template <typename IT>
  inline bex_nid_t
  forall(const bex_nid_t& f, IT rbegin, IT rend)
  {
    std::vector<bex_vid_t> vars;
    while (rbegin != rend) {
      vars.push_back(bex_vid_t{ static_cast<uint32_t>(*(rbegin++)) });
    }
    return bex_bdd_forall(_bdd, _as_bdd(f), vars.data(), vars.size());
  }

  // Relational product
  inline bex_nid_t
  relnext(const bex_nid_t& states, const bex_nid_t& relation, const bex_nid_t& /*support*/)
  {
    if (_relnext_vars.empty() && _varcount > 0) {
      assert(_varcount % 2 == 0);
      const int half = _varcount / 2;
      _relnext_vars.reserve(half);
      _relnext_from.reserve(half);
      _relnext_to.reserve(half);
      for (int v = 0; v < half; ++v) {
        const uint32_t even = static_cast<uint32_t>(2 * v);
        const uint32_t odd  = static_cast<uint32_t>(2 * v + 1);
        _relnext_vars.push_back(bex_vid_t{ even });
        _relnext_from.push_back(bex_vid_t{ odd });
        _relnext_to.push_back(ithvar(even));
      }
    }

    bex_nid_t conj = bex_bdd_and(_bdd, _as_bdd(states), _as_bdd(relation));
    bex_nid_t ex   = bex_bdd_exists(_bdd, conj, _relnext_vars.data(), _relnext_vars.size());
    return bex_bdd_subst(_bdd, ex, _relnext_from.data(), _relnext_to.data(), _relnext_from.size());
  }

  inline bex_nid_t
  relprev(const bex_nid_t& states, const bex_nid_t& relation, const bex_nid_t& /*support*/)
  {
    if (_relprev_vars.empty() && _varcount > 0) {
      assert(_varcount % 2 == 0);
      const int half = _varcount / 2;
      _relprev_vars.reserve(half);
      _relprev_from.reserve(half);
      _relprev_to.reserve(half);
      for (int v = 0; v < half; ++v) {
        const uint32_t even = static_cast<uint32_t>(2 * v);
        const uint32_t odd  = static_cast<uint32_t>(2 * v + 1);
        _relprev_vars.push_back(bex_vid_t{ odd });
        _relprev_from.push_back(bex_vid_t{ even });
        _relprev_to.push_back(ithvar(odd));
      }
    }

    bex_nid_t shifted = bex_bdd_subst(_bdd, _as_bdd(states), _relprev_from.data(), _relprev_to.data(), _relprev_from.size());
    bex_nid_t conj    = bex_bdd_and(_bdd, shifted, _as_bdd(relation));
    return bex_bdd_exists(_bdd, conj, _relprev_vars.data(), _relprev_vars.size());
  }

  // Satisfying assignment extraction
  inline std::vector<std::pair<int, char>>
  pickcube(const bex_nid_t& f)
  {
    bex_nid_t cur = _as_bdd(f);
    std::vector<std::pair<int, char>> res;
    if (cur.nid == bex_bot().nid) return res;

    bex_vid_t v;
    bex_nid_t hi, lo;
    while (bex_bdd_get_vhl(_bdd, cur, &v, &hi, &lo)) {
      if (lo.nid != bex_bot().nid) {
        res.emplace_back(static_cast<int>(v.vid), '0');
        cur = lo;
      } else {
        res.emplace_back(static_cast<int>(v.vid), '1');
        cur = hi;
      }
    }
    std::reverse(res.begin(), res.end());
    return res;
  }

  inline bex_nid_t
  satone(const bex_nid_t& f)
  {
    bex_nid_t cur = _as_bdd(f);
    if (cur.nid == bex_bot().nid) return bot();
    if (cur.nid == bex_top().nid) return top();

    auto cube_lits = pickcube(cur);
    bex_nid_t res = top();
    for (const auto& [var, val] : cube_lits) {
      bex_nid_t lit = (val == '1') ? ithvar(static_cast<uint32_t>(var))
                                   : nithvar(static_cast<uint32_t>(var));
      res = bex_bdd_and(_bdd, res, lit);
    }
    return res;
  }

  inline bex_nid_t
  satone(const bex_nid_t& f, const bex_nid_t& var_cube)
  {
    bex_nid_t cur = _as_bdd(f);
    if (cur.nid == bex_bot().nid) return bot();

    auto cube_lits = pickcube(cur);
    std::unordered_set<uint32_t> assigned;
    bex_nid_t res = top();
    for (const auto& [var, val] : cube_lits) {
      uint32_t uvar = static_cast<uint32_t>(var);
      assigned.insert(uvar);
      bex_nid_t lit = (val == '1') ? ithvar(uvar) : nithvar(uvar);
      res = bex_bdd_and(_bdd, res, lit);
    }

    // Complete minterm over any unconstrained variables present in var_cube.
    bex_nid_t c = _as_bdd(var_cube);
    bex_vid_t v;
    bex_nid_t hi, lo;
    while (bex_bdd_get_vhl(_bdd, c, &v, &hi, &lo)) {
      if (assigned.find(v.vid) == assigned.end()) {
        res = bex_bdd_and(_bdd, res, nithvar(v.vid));
      }
      c = (hi.nid != bex_bot().nid) ? hi : lo;
    }
    return res;
  }
};

// Global adapter pointer for operators (not thread-safe, but needed for template compatibility)
extern thread_local bex_bdd_adapter* g_bex_adapter;

// Operators for bex_nid_t to work with template code
inline bex_nid_t operator&(const bex_nid_t& lhs, const bex_nid_t& rhs) {
  return g_bex_adapter ? g_bex_adapter->apply_and(lhs, rhs) : lhs;
}

inline bex_nid_t operator|(const bex_nid_t& lhs, const bex_nid_t& rhs) {
  return g_bex_adapter ? g_bex_adapter->apply_or(lhs, rhs) : lhs;
}

inline bex_nid_t operator~(const bex_nid_t& f) {
  return g_bex_adapter ? g_bex_adapter->apply_not(f) : f;
}

inline bex_nid_t& operator&=(bex_nid_t& lhs, const bex_nid_t& rhs) {
  if (g_bex_adapter) lhs = g_bex_adapter->apply_and(lhs, rhs);
  return lhs;
}

inline bex_nid_t& operator|=(bex_nid_t& lhs, const bex_nid_t& rhs) {
  if (g_bex_adapter) lhs = g_bex_adapter->apply_or(lhs, rhs);
  return lhs;
}

inline bool operator==(const bex_nid_t& lhs, const bex_nid_t& rhs) {
  return g_bex_adapter ? g_bex_adapter->equal(lhs, rhs) : lhs.nid == rhs.nid;
}

inline bool operator!=(const bex_nid_t& lhs, const bex_nid_t& rhs) {
  return !(lhs == rhs);
}

inline bex_nid_t operator-(const bex_nid_t& lhs, const bex_nid_t& rhs) {
  return g_bex_adapter ? g_bex_adapter->apply_diff(lhs, rhs) : lhs;
}

inline bex_nid_t operator^(const bex_nid_t& lhs, const bex_nid_t& rhs) {
  return g_bex_adapter ? g_bex_adapter->apply_xor(lhs, rhs) : lhs;
}
