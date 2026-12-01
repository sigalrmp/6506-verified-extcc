// Port of Algorithm CC (`ExtCC/CC.lean`) with its pieces: the base case
// (`ExtCC/BaseCase.lean`), relabeling (`ExtCC/Relabel.lean`) and contraction
// (`ExtCC/Contract.lean`). Like the Lean code, it is written once against an interface
// `Mem` with stream type `Mem::S<T>` and the operations sortBy, filterMap, split, append,
// mergeJoin, load, store, length and memSize. Two instances: `Device` (device.hpp) and
// `Model` (below, the proof model's charges on plain vectors).
#pragma once

#include <optional>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

#include "cost.hpp"
#include "workload.hpp"

namespace extcc {

// ---- base case (pure part) ----

// `vertices`: distinct endpoints in first-occurrence order (e.1, e.2 for each edge).
inline std::vector<u64> vertices(const std::vector<Edge>& E) {
  std::unordered_set<u64> seen;
  std::vector<u64> out;
  for (const Edge& e : E)
    for (u64 v : {e.first, e.second})
      if (seen.insert(v).second) out.push_back(v);
  return out;
}

// `fixLabels E ∅`: min-label propagation, passes over E in order until one changes nothing.
// A vertex absent from the map is its own label (`label`).
inline std::unordered_map<u64, u64> fixLabels(const std::vector<Edge>& E) {
  std::unordered_map<u64, u64> lab;
  auto label = [&](u64 v) {
    auto it = lab.find(v);
    return it == lab.end() ? v : it->second;
  };
  bool changed = true;
  while (changed) {
    changed = false;  // `relaxAll`: one pass, flag cleared
    for (const Edge& e : E) {  // `relaxEdge`
      u64 a = label(e.first), b = label(e.second);
      u64 m = std::min(a, b);
      lab[e.first] = m;
      lab[e.second] = m;
      changed = changed || m < a || m < b;
    }
  }
  return lab;
}

// `baseForest`: arcs (r v, v) for each vertex v (in `vertices` order) with r v ≠ v.
inline std::vector<Edge> baseForest(const std::vector<Edge>& E) {
  auto lab = fixLabels(E);
  std::vector<Edge> out;
  for (u64 v : vertices(E)) {
    auto it = lab.find(v);
    u64 r = it == lab.end() ? v : it->second;
    if (r != v) out.emplace_back(r, v);
  }
  return out;
}

// The order in which the base case stores its arcs. `Lean` is Lean's order; the others
// exist to test that no count and not the forest (as a set) depends on it (README).
enum class BaseOrder { Lean, Reverse, Shuffle };

struct CCConfig {
  BaseOrder order = BaseOrder::Lean;
  u64 seed = 0;   // for Shuffle
  u64 calls = 0;  // base-case calls so far (each Shuffle call uses a fresh seed)
};

// ---- the algorithm ----

// Keys and join steps are stateless lambdas (not functions) so the device's templates
// inline them.
inline constexpr auto keyFst = [](const Edge& e) -> u64 { return e.first; };
inline constexpr auto keySnd = [](const Edge& e) -> u64 { return e.second; };

// `relabelSnd`, `relabelFst`.
inline constexpr auto relabelSnd = [](const Edge& e, const std::optional<Edge>& m) -> Edge {
  return m ? Edge{e.first, m->first} : e;
};
inline constexpr auto relabelFst = [](const Edge& e, const std::optional<Edge>& m) -> Edge {
  return m ? Edge{m->first, e.second} : e;
};
// `dropLoop`.
inline constexpr auto dropLoop = [](const Edge& e) -> std::optional<Edge> {
  return e.first == e.second ? std::nullopt : std::optional<Edge>(e);
};

// `baseCase`: load, baseForest, store.
template <class Mem>
typename Mem::template S<Edge> baseCase(Mem& mem, const typename Mem::template S<Edge>& E,
                                        CCConfig& cfg) {
  std::vector<Edge> l = mem.load(E);
  std::vector<Edge> F = baseForest(l);
  if (cfg.order == BaseOrder::Reverse) std::reverse(F.begin(), F.end());
  if (cfg.order == BaseOrder::Shuffle) shuffleArray(cfg.seed * 1000003 + cfg.calls, F);
  cfg.calls += 1;
  return mem.store(F);
}

// `relabel F I` (RL(F, I), Section 3.2): sort F by child, sort I by second component,
// merge-join; sort by first component, merge-join with the same sorted F.
template <class Mem>
typename Mem::template S<Edge> relabel(Mem& mem, const typename Mem::template S<Edge>& F,
                                       const typename Mem::template S<Edge>& I) {
  auto Fs = mem.sortBy(keySnd, F);
  auto I1 = mem.sortBy(keySnd, I);
  auto I2 = mem.template mergeJoin<Edge>(keySnd, keySnd, relabelSnd, I1, Fs);
  auto I3 = mem.sortBy(keyFst, I2);
  return mem.template mergeJoin<Edge>(keyFst, keySnd, relabelFst, I3, Fs);
}

// `contract F E₂`: relabel, then drop loops.
template <class Mem>
typename Mem::template S<Edge> contract(Mem& mem, const typename Mem::template S<Edge>& F,
                                        const typename Mem::template S<Edge>& E2) {
  auto R = relabel(mem, F, E2);
  return mem.template filterMap<Edge>(dropLoop, R);
}

// `cc E`.
template <class Mem>
typename Mem::template S<Edge> cc(Mem& mem, const typename Mem::template S<Edge>& E,
                                  CCConfig& cfg) {
  if (Mem::length(E) <= mem.memSize()) return baseCase(mem, E, cfg);
  auto [E1, E2] = mem.split(E);
  auto F1 = cc(mem, E1, cfg);
  auto G = contract(mem, F1, E2);
  auto Fp = cc(mem, G, cfg);
  auto R = relabel(mem, Fp, F1);
  return mem.append(Fp, R);
}

// ---- the proof model's charges ----

// Plain vectors with the list semantics of `LawfulExtMem` (stable sort, `List.filterMap`,
// split at ⌊n/2⌋, append, first-match join, load, store), charging `exactCosts P` per
// operation as `ModelStream` does. `time` after `cc` is Bench's `modelCharge` (the initial
// `store` of the input is not charged: the caller builds the input vector directly).
struct Model {
  explicit Model(Machine P) : P(P) {}
  Machine P;
  u64 time = 0;

  template <class T>
  using S = std::vector<T>;
  u64 memSize() const { return P.M; }
  template <class T>
  static u64 length(const std::vector<T>& s) { return s.size(); }

  template <class T, class K>
  std::vector<T> sortBy(K key, const std::vector<T>& s) {
    time += P.sort(s.size());
    std::vector<T> t(s);
    std::stable_sort(t.begin(), t.end(), [&](const T& a, const T& b) { return key(a) < key(b); });
    return t;
  }
  template <class U, class T, class F>
  std::vector<U> filterMap(F f, const std::vector<T>& s) {
    std::vector<U> out;
    for (const T& a : s)
      if (auto r = f(a)) out.push_back(*r);
    time += P.scan(s.size()) + P.scan(out.size());
    return out;
  }
  template <class T>
  std::pair<std::vector<T>, std::vector<T>> split(const std::vector<T>& s) {
    u64 h = s.size() / 2;
    time += P.scan(s.size()) + P.scan(h) + P.scan(s.size() - h);
    return {std::vector<T>(s.begin(), s.begin() + h), std::vector<T>(s.begin() + h, s.end())};
  }
  template <class T>
  std::vector<T> append(const std::vector<T>& s, const std::vector<T>& t) {
    time += P.scan(s.size()) + P.scan(t.size()) + P.scan(s.size() + t.size());
    std::vector<T> u(s);
    u.insert(u.end(), t.begin(), t.end());
    return u;
  }
  // First match: each a gets the first b (in `bs` order) with keyB b == keyA a.
  template <class R, class A, class Bt, class KA, class KB, class F>
  std::vector<R> mergeJoin(KA keyA, KB keyB, F f, const std::vector<A>& as, const std::vector<Bt>& bs) {
    time += P.scan(as.size()) + P.scan(bs.size()) + P.scan(as.size());
    std::unordered_map<u64, std::size_t> first;
    for (std::size_t j = 0; j < bs.size(); ++j) first.emplace(keyB(bs[j]), j);
    std::vector<R> out;
    out.reserve(as.size());
    for (const A& a : as) {
      auto it = first.find(keyA(a));
      out.push_back(f(a, it == first.end() ? std::optional<Bt>() : std::optional<Bt>(bs[it->second])));
    }
    return out;
  }
  template <class T>
  std::vector<T> load(const std::vector<T>& s) {
    time += P.scan(s.size());
    return s;
  }
  template <class T>
  std::vector<T> store(const std::vector<T>& l) {
    time += P.scan(l.size());
    return l;
  }
};

}  // namespace extcc
