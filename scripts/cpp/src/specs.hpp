// Port of the sweep definitions in `scripts/bench/Bench.lean`: `Spec`, `Kind.instance`,
// `specGrid` and the `main` sweep. `specGrid` keeps the first occurrence of each distinct
// spec, as Lean's `List.eraseDups` does, so the order matches Bench's.
#pragma once

#include <string>
#include <vector>

#include "workload.hpp"

namespace extcc {

struct Spec {
  Family family;
  u64 seed = 0;
  bool permute = true;
  u64 M = 0, B = 0, k = 0, c = 2;

  bool operator==(const Spec& o) const {
    return family == o.family && seed == o.seed && permute == o.permute && M == o.M &&
           B == o.B && k == o.k && c == o.c;
  }
  // `family,params,permute,seed,M,B,k,c`, the identifying fields of a CSV row.
  std::string key() const;
};

// ⌊√m⌋ (`Bench.isqrt`).
u64 isqrt(u64 m);

// `Bench.Kind`: a family shape scaled to a target edge count.
struct Kind {
  enum Tag { Gnm, Grid, Cubes, Path } tag;
  u64 density = 0;  // for Gnm
  Family instance(u64 m) const;
  bool operator==(const Kind& o) const { return tag == o.tag && density == o.density; }
};

constexpr u64 cubesLayers = 16;

std::vector<Kind> allKinds();

// A fan-in: k = M/B - 1 (`textbook`, fixed == 0) or a fixed k.
struct FanIn {
  u64 fixed = 0;
  u64 k(u64 M, u64 B) const { return fixed ? fixed : M / B - 1; }
};

std::vector<Spec> specGrid(const std::vector<std::pair<u64, u64>>& machines,
                           const std::vector<u64>& sizes, const std::vector<u64>& seeds,
                           const std::vector<Kind>& kinds, const std::vector<FanIn>& fanIns,
                           u64 pathMaxM = 1024);

// The `main` sweep (656 specs).
std::vector<Spec> mainSweep();

}  // namespace extcc
