#include "workload.hpp"

#include <algorithm>
#include <numeric>
#include <unordered_set>

namespace extcc {

std::vector<Edge> randomGraph(u64 seed, u64 n, u64 m, u64 scale, u64 offset) {
  std::vector<Edge> out;
  out.reserve(m);
  u64 s = lcg(seed + 1);
  for (u64 k = 0; k < m; ++k) {
    u64 s1 = lcg(s);
    u64 s2 = lcg(s1);
    out.emplace_back((s1 >> 33) % n * scale + offset, (s2 >> 33) % n * scale + offset);
    s = s2;
  }
  return out;
}

std::vector<std::vector<Edge>> randomGraphSuite(u64 seeds) {
  std::vector<std::vector<Edge>> out;
  for (u64 seed = 0; seed < seeds; ++seed) {
    out.push_back(randomGraph(seed, 5, seed % 9));
    out.push_back(randomGraph(seed, 12, seed % 25 + 5));
    out.push_back(randomGraph(seed, 40, seed % 33 + 8));
  }
  return out;
}

std::vector<Edge> randomRecords(u64 seed, u64 n, u64 range) {
  std::vector<Edge> out;
  out.reserve(n);
  u64 s = lcg(seed + 1);
  for (u64 i = 0; i < n; ++i) {
    out.emplace_back((s >> 33) % range, i);
    s = lcg(s);
  }
  return out;
}

std::vector<u64> randomPerm(u64 seed, u64 n) {
  std::vector<u64> a(n);
  std::iota(a.begin(), a.end(), u64{0});
  shuffleArray(seed, a);
  return a;
}

std::vector<Edge> arrange(u64 seed, bool permute, u64 n, std::vector<Edge> E) {
  if (permute) {
    std::vector<u64> pi = randomPerm(2 * seed + 1, n);
    // Lean's `π[e.1]?.getD e.1`: out-of-range labels stay as they are.
    auto img = [&](u64 v) { return v < pi.size() ? pi[v] : v; };
    for (auto& e : E) e = {img(e.first), img(e.second)};
  }
  shuffleArray(2 * seed + 2, E);
  return E;
}

namespace {
struct PairHash {
  std::size_t operator()(const Edge& e) const {
    return std::hash<u64>()(e.first * 0x9E3779B97F4A7C15ULL ^ e.second);
  }
};
}  // namespace

std::vector<Edge> gnmEdges(u64 seed, u64 n, u64 m) {
  std::unordered_set<Edge, PairHash> seen;
  std::vector<Edge> out;
  out.reserve(m);
  u64 s = lcg(seed + 1);
  for (u64 it = 0; it < 8 * m + 64; ++it) {
    if (out.size() >= m) break;
    u64 s1 = lcg(s);
    u64 s2 = lcg(s1);
    s = s2;
    u64 u = (s1 >> 33) % n;
    u64 v = (s2 >> 33) % n;
    Edge key{std::min(u, v), std::max(u, v)};
    if (u != v && !seen.count(key)) {
      seen.insert(key);
      out.emplace_back(u, v);
    }
  }
  return out;
}

std::vector<Edge> gridEdges(u64 w, u64 h) {
  std::vector<Edge> out;
  for (u64 y = 0; y < h; ++y)
    for (u64 x = 0; x < w; ++x) {
      u64 v = y * w + x;
      if (x + 1 < w) out.emplace_back(v, v + 1);
      if (y + 1 < h) out.emplace_back(v, v + w);
    }
  return out;
}

// Lean's `x - d` on `Nat` truncates at 0.
static u64 tsub(u64 a, u64 b) { return a >= b ? a - b : 0; }

std::vector<Edge> ggridEdges(u64 w, u64 h, u64 d, u64 base) {
  std::vector<Edge> out;
  for (u64 y = 0; y < h; ++y)
    for (u64 x = 0; x < w; ++x)
      for (u64 y2 = y; y2 < std::min(h, y + d + 1); ++y2)
        for (u64 x2 = tsub(x, d); x2 < std::min(w, x + d + 1); ++x2)
          if (y2 > y || x2 > x) out.emplace_back(base + y * w + x, base + y2 * w + x2);
  return out;
}

std::vector<Edge> cubesEdges(u64 layers, u64 w, u64 h, u64 d) {
  std::vector<Edge> out;
  for (u64 l = 0; l < layers; ++l) {
    auto g = ggridEdges(w, h, d, l * w * h);
    out.insert(out.end(), g.begin(), g.end());
  }
  return out;
}

std::vector<Edge> pathEdges(u64 n) {
  std::vector<Edge> out;
  for (u64 i = 0; i < tsub(n, 1); ++i) out.emplace_back(i, i + 1);
  return out;
}

u64 Family::numVertices() const {
  switch (kind) {
    case Gnm: return p[0];
    case Grid: return p[0] * p[1];
    case Cubes: return p[0] * p[1] * p[2];
    case Path: return p[0];
  }
  return 0;
}

u64 ggridNumEdges(u64 w, u64 h, u64 d) {
  u64 sx = w, sy = h;
  for (u64 i = 0; i < d; ++i) {
    sx += 2 * tsub(w, i + 1);
    sy += 2 * tsub(h, i + 1);
  }
  return tsub(sx * sy, w * h) / 2;
}

u64 Family::numEdges() const {
  switch (kind) {
    case Gnm: return p[1];
    case Grid: return tsub(p[0], 1) * p[1] + p[0] * tsub(p[1], 1);
    case Cubes: return p[0] * ggridNumEdges(p[1], p[2], p[3]);
    case Path: return tsub(p[0], 1);
  }
  return 0;
}

std::vector<Edge> Family::edges(u64 seed) const {
  switch (kind) {
    case Gnm: return gnmEdges(seed, p[0], p[1]);
    case Grid: return gridEdges(p[0], p[1]);
    case Cubes: return cubesEdges(p[0], p[1], p[2], p[3]);
    case Path: return pathEdges(p[0]);
  }
  return {};
}

std::string Family::name() const {
  switch (kind) {
    case Gnm: return "gnm";
    case Grid: return "grid";
    case Cubes: return "cubes";
    case Path: return "path";
  }
  return "";
}

std::string Family::params() const {
  auto s = [](u64 v) { return std::to_string(v); };
  switch (kind) {
    case Gnm: return "n=" + s(p[0]) + ";m=" + s(p[1]);
    case Grid: return "w=" + s(p[0]) + ";h=" + s(p[1]);
    case Cubes:
      return "layers=" + s(p[0]) + ";w=" + s(p[1]) + ";h=" + s(p[2]) + ";d=" + s(p[3]);
    case Path: return "n=" + s(p[0]);
  }
  return "";
}

bool Family::operator==(const Family& o) const {
  return kind == o.kind && std::equal(p, p + 4, o.p);
}

std::vector<Edge> generate(const Family& f, u64 seed, bool permute) {
  return arrange(seed, permute, f.numVertices(), f.edges(seed));
}

}  // namespace extcc
