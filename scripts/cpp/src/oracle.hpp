// Independent correctness check of a forest against its graph, by union-find. Shares no
// code with cc.hpp.
#pragma once

#include <numeric>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>

#include "workload.hpp"

namespace extcc {

struct OracleResult {
  bool ok = true;
  std::string why;      // first failure, if any
  bool rootIsMin = true;  // every root is the smallest vertex of its component (not required)
  u64 components = 0;
};

// Checks that F (arcs (parent, child)) is a star forest whose stars are exactly the
// connected components of E: children distinct; no parent is a child; every vertex of F is
// an endpoint of E; for endpoints u, v, root(u) = root(v) iff u, v are connected in E,
// where root(x) = x's parent if x is a child, else x.
inline OracleResult checkForest(const std::vector<Edge>& E, const std::vector<Edge>& F) {
  OracleResult res;
  auto fail = [&](std::string w) {
    if (res.ok) { res.ok = false; res.why = std::move(w); }
  };
  std::unordered_map<u64, std::size_t> idx;
  std::vector<u64> verts;
  for (const Edge& e : E)
    for (u64 v : {e.first, e.second})
      if (idx.emplace(v, verts.size()).second) verts.push_back(v);
  std::vector<std::size_t> par(verts.size());
  std::iota(par.begin(), par.end(), std::size_t{0});
  auto find = [&](std::size_t x) {
    while (par[x] != x) { par[x] = par[par[x]]; x = par[x]; }
    return x;
  };
  for (const Edge& e : E) {
    std::size_t a = find(idx[e.first]), b = find(idx[e.second]);
    if (a != b) par[a] = b;
  }
  std::unordered_map<u64, u64> parent;  // child -> parent
  for (const Edge& a : F) {
    if (!parent.emplace(a.second, a.first).second) fail("child " + std::to_string(a.second) + " twice");
    if (!idx.count(a.first) || !idx.count(a.second)) fail("arc with a vertex not in E");
  }
  for (const Edge& a : F)
    if (parent.count(a.first)) fail("parent " + std::to_string(a.first) + " is a child");
  if (!res.ok) return res;
  std::unordered_map<std::size_t, u64> compRoot;  // component -> forest root
  std::unordered_map<u64, std::size_t> rootComp;  // forest root -> component
  std::unordered_map<std::size_t, u64> compMin;
  for (std::size_t i = 0; i < verts.size(); ++i) {
    u64 v = verts[i];
    auto it = parent.find(v);
    u64 r = it == parent.end() ? v : it->second;
    std::size_t c = find(i);
    auto [ci, cnew] = compRoot.emplace(c, r);
    if (!cnew && ci->second != r) fail("component with two roots");
    auto [ri, rnew] = rootComp.emplace(r, c);
    if (!rnew && ri->second != c) fail("root " + std::to_string(r) + " in two components");
    auto [mi, mnew] = compMin.emplace(c, v);
    if (!mnew && v < mi->second) mi->second = v;
  }
  for (auto& [c, r] : compRoot)
    if (compMin[c] != r) res.rootIsMin = false;
  res.components = compRoot.size();
  return res;
}

}  // namespace extcc
