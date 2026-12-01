#include "specs.hpp"

#include <algorithm>

namespace extcc {

std::string Spec::key() const {
  auto s = [](u64 v) { return std::to_string(v); };
  return family.name() + "," + family.params() + "," + (permute ? "true" : "false") + "," +
         s(seed) + "," + s(M) + "," + s(B) + "," + s(k) + "," + s(c);
}

u64 isqrt(u64 m) {
  // Bisection as in Bench (lo*lo <= m < hi*hi); m stays far below 2^32 here.
  u64 lo = 0, hi = m + 1;
  while (hi - lo > 1) {
    u64 mid = (lo + hi) / 2;
    if (mid * mid <= m) lo = mid; else hi = mid;
  }
  return lo;
}

Family Kind::instance(u64 m) const {
  switch (tag) {
    case Gnm: return Family::gnm(std::max(m / density, 2 * isqrt(m) + 2), m);
    case Grid: { u64 w = isqrt(m / 2); return Family::grid(w, w); }
    case Cubes: { u64 w = isqrt(m / (4 * cubesLayers)); return Family::cubes(cubesLayers, w, w, 1); }
    case Path: return Family::path(m + 1);
  }
  return Family::path(0);
}

std::vector<Kind> allKinds() {
  return {{Kind::Gnm, 2}, {Kind::Gnm, 5}, {Kind::Gnm, 10}, {Kind::Gnm, 20},
          {Kind::Grid, 0}, {Kind::Cubes, 0}, {Kind::Path, 0}};
}

std::vector<Spec> specGrid(const std::vector<std::pair<u64, u64>>& machines,
                           const std::vector<u64>& sizes, const std::vector<u64>& seeds,
                           const std::vector<Kind>& kinds, const std::vector<FanIn>& fanIns,
                           u64 pathMaxM) {
  std::vector<Spec> out;
  for (auto [M, B] : machines)
    for (u64 m : sizes)
      for (u64 seed : seeds)
        for (const Kind& kd : kinds) {
          if (kd.tag == Kind::Path && M > pathMaxM) continue;
          for (const FanIn& fi : fanIns) {
            Spec s{kd.instance(m), seed, true, M, B, fi.k(M, B), 2};
            if (std::find(out.begin(), out.end(), s) == out.end()) out.push_back(s);
          }
        }
  return out;
}

std::vector<Spec> mainSweep() {
  std::vector<std::pair<u64, u64>> machines = {{64, 16},    {256, 16},  {1024, 16}, {4096, 16},
                                               {1024, 4},   {1024, 64}, {1024, 256}};
  std::vector<u64> sizes = {1u << 12, 1u << 14, 1u << 16, 1u << 18};
  return specGrid(machines, sizes, {0, 1}, allKinds(), {FanIn{0}, FanIn{3}});
}

}  // namespace extcc
