// Port of `Workload.lean`: seeded generators for random graphs and the benchmark
// families. All randomness comes from one 64-bit LCG. Lean's `Nat` arithmetic
// `(s * a + c) % 2^64` is exactly unsigned 64-bit wrap-around, and `s / 2^33` is
// `s >> 33`, so every function here returns the same values as its Lean namesake
// (checked against Lean's output by `make test`).
#pragma once

#include <cstdint>
#include <string>
#include <utility>
#include <vector>

namespace extcc {

using u64 = std::uint64_t;
using Edge = std::pair<u64, u64>;

// One step of the LCG (`lcg`).
inline u64 lcg(u64 s) { return s * 6364136223846793005ULL + 1442695040888963407ULL; }

// `randomGraph seed n m scale offset`: m pseudo-random edges on {0..n-1}, scaled and shifted.
std::vector<Edge> randomGraph(u64 seed, u64 n, u64 m, u64 scale = 1, u64 offset = 0);

// `randomGraphSuite seeds`: for each seed, graphs on 5, 12 and 40 vertices.
std::vector<std::vector<Edge>> randomGraphSuite(u64 seeds);

// `randomRecords seed n range`: n records (key, i) with keys below `range`.
std::vector<Edge> randomRecords(u64 seed, u64 n, u64 range);

// `lcgIndex s i`: a pseudo-random index in [0, i].
inline u64 lcgIndex(u64 s, u64 i) { return (s >> 33) % (i + 1); }

// `shuffleArray seed a`: Fisher-Yates shuffle, in place.
template <class T>
void shuffleArray(u64 seed, std::vector<T>& a) {
  u64 s = lcg(seed + 1);
  for (std::size_t t = 1; t < a.size(); ++t) {
    std::size_t i = a.size() - t;
    std::size_t j = static_cast<std::size_t>(lcgIndex(s, i));
    std::swap(a[i], a[j]);
    s = lcg(s);
  }
}

// `randomPerm seed n`: a permutation of {0..n-1}, as the array of images.
std::vector<u64> randomPerm(u64 seed, u64 n);

// `arrange seed permute n E`: optionally relabel by `randomPerm (2 seed + 1) n`, then
// shuffle the edges with seed `2 seed + 2`.
std::vector<Edge> arrange(u64 seed, bool permute, u64 n, std::vector<Edge> E);

std::vector<Edge> gnmEdges(u64 seed, u64 n, u64 m);
std::vector<Edge> gridEdges(u64 w, u64 h);
std::vector<Edge> ggridEdges(u64 w, u64 h, u64 d, u64 base);
std::vector<Edge> cubesEdges(u64 layers, u64 w, u64 h, u64 d);
std::vector<Edge> pathEdges(u64 n);

// `Family`: a benchmark graph family with its parameters.
struct Family {
  enum Kind { Gnm, Grid, Cubes, Path } kind;
  // gnm: n, m; grid: w, h; cubes: layers, w, h, d; path: n.
  u64 p[4] = {0, 0, 0, 0};

  static Family gnm(u64 n, u64 m) { return {Gnm, {n, m, 0, 0}}; }
  static Family grid(u64 w, u64 h) { return {Grid, {w, h, 0, 0}}; }
  static Family cubes(u64 l, u64 w, u64 h, u64 d) { return {Cubes, {l, w, h, d}}; }
  static Family path(u64 n) { return {Path, {n, 0, 0, 0}}; }

  u64 numVertices() const;
  u64 numEdges() const;
  std::vector<Edge> edges(u64 seed) const;
  std::string name() const;
  std::string params() const;
  bool operator==(const Family& o) const;
};

u64 ggridNumEdges(u64 w, u64 h, u64 d);

// `generate f seed permute`.
std::vector<Edge> generate(const Family& f, u64 seed, bool permute = true);

}  // namespace extcc
