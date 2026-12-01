// `unit`: per-operation checks of the C++ device, on the machines, lengths and inputs of
// the Lean tests they mirror (named in each section), plus cc on small graphs with the
// totals the Lean tests pin.
#include <algorithm>
#include <cstdio>
#include <functional>
#include <optional>
#include <string>
#include <vector>

#include "cc.hpp"
#include "device.hpp"
#include "oracle.hpp"
#include "workload.hpp"

using namespace extcc;

static int failures = 0;
static void report(bool ok, const std::string& name, const std::string& what) {
  std::printf("%s %s: %s\n", ok ? "PASS" : "FAIL", name.c_str(), what.c_str());
  if (!ok) ++failures;
}

using Rec = std::pair<u64, u64>;
static std::vector<u64> range(u64 n) {
  std::vector<u64> v(n);
  for (u64 i = 0; i < n; ++i) v[i] = i;
  return v;
}

// ---------------- ExtCCTest/Device.lean ----------------

static const Machine dev{6, 2, 2, 2}, dev3{9, 3, 2, 2};

static bool ofListOk(const Machine& P, u64 n) {
  Device d(P);
  auto s = d.ofList(range(n));
  return s.data == range(n) && s.length() == n && d.st == DevStats{};
}

static bool filterMapOk(const Machine& P, std::function<std::optional<u64>(u64)> f, u64 n) {
  std::vector<u64> l = range(n), out;
  for (u64 x : l)
    if (auto y = f(x)) out.push_back(*y);
  Device d(P);
  auto s = d.ofList(l);
  auto t = d.filterMap<u64>(f, s);
  return t.data == out && d.st.reads == P.scan(n) && d.st.writes == P.scan(out.size()) && d.st.held == 0 &&
         d.st.peak <= 2 * P.B;
}

static bool splitOk(const Machine& P, u64 n) {
  std::vector<u64> l = range(n);
  Device d(P);
  auto s = d.ofList(l);
  auto [t1, t2] = d.split(s);
  return t1.data == std::vector<u64>(l.begin(), l.begin() + n / 2) &&
         t2.data == std::vector<u64>(l.begin() + n / 2, l.end()) && d.st.reads == P.scan(n) &&
         d.st.writes == P.scan(n / 2) + P.scan(n - n / 2) && d.st.held == 0 && d.st.peak <= 3 * P.B;
}

static bool appendOk(const Machine& P, u64 a, u64 b) {
  std::vector<u64> l1 = range(a), l2 = range(b);
  for (auto& x : l2) x += 100;
  Device d(P);
  auto s = d.ofList(l1);
  auto t = d.ofList(l2);
  auto u = d.append(s, t);
  std::vector<u64> both(l1);
  both.insert(both.end(), l2.begin(), l2.end());
  return u.data == both && d.st.reads == P.scan(a) + P.scan(b) && d.st.writes == P.scan(a + b) &&
         d.st.held == 0 && d.st.peak <= 2 * P.B;
}

static bool loadOk(const Machine& P, u64 n) {
  Device d(P);
  auto s = d.ofList(range(n));
  auto l = d.load(s);
  return l == range(n) && d.st.reads == P.scan(n) && d.st.writes == 0 && d.st.held == 0 && d.st.peak <= P.B;
}

static bool storeOk(const Machine& P, u64 n) {
  Device d(P);
  auto s = d.store(range(n));
  return s.data == range(n) && d.st.reads == 0 && d.st.writes == P.scan(n) && d.st.held == 0 &&
         d.st.peak <= P.B;
}

static void deviceTests() {
  auto evensHalved = [](u64 x) { return x % 2 == 0 ? std::optional<u64>(x / 2) : std::nullopt; };
  auto some = [](u64 x) { return std::optional<u64>(x); };
  auto none = [](u64) { return std::optional<u64>(); };
  auto drop1mod3 = [](u64 x) { return x % 3 == 1 ? std::nullopt : std::optional<u64>(x); };
  bool ok = true;
  for (u64 n = 0; n < 14; ++n) ok = ok && ofListOk(dev, n) && ofListOk(dev3, n);
  report(ok, "device/ofList", "n < 14 on M=6,B=2 and M=9,B=3: records back, nothing counted");
  ok = true;
  for (u64 n = 0; n < 14; ++n)
    ok = ok && filterMapOk(dev, evensHalved, n) && filterMapOk(dev3, evensHalved, n) && filterMapOk(dev, some, n) &&
         filterMapOk(dev3, some, n) && filterMapOk(dev, none, n) && filterMapOk(dev3, drop1mod3, n);
  report(ok, "device/filterMap", "n < 14, four functions: law, reads = scan n, writes = scan kept, held 0, peak <= 2B");
  ok = true;
  for (u64 n = 0; n < 14; ++n) {
    Device d(dev3);
    auto s = d.ofList(range(n));
    d.filterMap<u64>(some, s);
    ok = ok && d.st.peak == 2 * std::min(n, dev3.B);
  }
  report(ok, "device/filterMap-peak", "keeping every record on M=9,B=3: peak = 2 min(n, B) exactly");
  ok = true;
  for (u64 n = 0; n < 14; ++n) ok = ok && splitOk(dev, n) && splitOk(dev3, n);
  report(ok, "device/split", "n < 14: halves, reads = scan n, writes = scan(n/2) + scan(n - n/2), peak <= 3B");
  ok = true;
  for (u64 a = 0; a < 8; ++a)
    for (u64 b = 0; b < 8; ++b) ok = ok && appendOk(dev, a, b) && appendOk(dev3, a, b);
  report(ok, "device/append", "a, b < 8: concatenation, reads = scan a + scan b, writes = scan(a+b), peak <= 2B");
  ok = loadOk(dev, 0) && loadOk(dev, 1) && loadOk(dev, 4) && loadOk(dev, 5) && loadOk(dev, 6) && loadOk(dev3, 2) &&
       loadOk(dev3, 7) && loadOk(dev3, 9);
  report(ok, "device/load", "n in {0,1,4,5,6} (M=6) and {2,7,9} (M=9): reads = scan n, writes 0, peak <= B");
  ok = true;
  for (u64 n = 0; n < 14; ++n) ok = ok && storeOk(dev, n) && storeOk(dev3, n);
  report(ok, "device/store", "n < 14: reads 0, writes = scan n, held 0, peak <= B");
}

// ---------------- the oracle (oracle.hpp) rejects wrong forests ----------------

static void oracleTests() {
  // Two components: {1, 2, 3} (path 1-2-3) and {5, 7}.
  std::vector<Edge> E = {{2, 1}, {2, 3}, {7, 5}};
  bool ok = checkForest(E, {{1, 2}, {1, 3}, {5, 7}}).ok &&      // right
            checkForest(E, {{3, 1}, {3, 2}, {7, 5}}).ok &&      // right, other roots
            !checkForest(E, {{1, 2}, {5, 7}}).ok &&              // 3 left out: a third root
            !checkForest(E, {{1, 2}, {2, 3}, {5, 7}}).ok &&      // depth 2
            !checkForest(E, {{1, 2}, {1, 3}, {1, 5}, {1, 7}}).ok &&  // components merged
            !checkForest(E, {{1, 2}, {1, 3}, {5, 7}, {9, 5}}).ok &&  // invented vertex, 5 twice
            !checkForest(E, {{1, 2}, {1, 3}, {5, 7}, {5, 7}}).ok &&  // child twice
            !checkForest(E, {{1, 2}, {1, 3}, {1, 3}, {5, 7}}).ok;
  report(ok, "oracle/rejects", "accepts two right forests; rejects a missing arc, depth 2, merged components, "
                               "an invented vertex, a repeated child");
}

// ---------------- ExtCCTest/DeviceSort.lean ----------------

static u64 passes(const Machine& P, u64 n) { return 1 + clog(P.k, ceilDiv(n, P.M)); }

static bool sortOk(const Machine& P, const std::vector<Rec>& l) {
  u64 n = l.size();
  Device d(P);
  auto s = d.ofList(l);
  auto t = d.sortBy([](const Rec& r) { return r.first; }, s);
  std::vector<Rec> want(l);
  std::stable_sort(want.begin(), want.end(), [](const Rec& a, const Rec& b) { return a.first < b.first; });
  bool stable = true;
  for (std::size_t i = 0; i + 1 < t.data.size(); ++i) {
    const Rec &a = t.data[i], &b = t.data[i + 1];
    stable = stable && (a.first < b.first || (a.first == b.first && a.second < b.second));
  }
  u64 blocks = ceilDiv(n, P.B) * passes(P, n);
  return t.data == want && stable && d.st.reads == blocks && d.st.writes == blocks &&
         d.st.reads + d.st.writes <= P.sort(n) && (P.c != 2 || d.st.reads + d.st.writes == P.sort(n)) &&
         d.st.held == 0 && d.st.peak == std::min(n, P.M);
}

static void sortTests() {
  const std::vector<std::pair<std::string, Machine>> ms = {{"M=6,B=2,k=2", {6, 2, 2, 2}},
                                                           {"M=9,B=3,k=2", {9, 3, 2, 2}},
                                                           {"M=8,B=2,k=3", {8, 2, 3, 2}},
                                                           {"M=4,B=1,k=3,c=3", {4, 1, 3, 3}},
                                                           {"M=12,B=2,k=2", {12, 2, 2, 2}}};
  for (auto& [name, P] : ms) {
    bool ok = true;
    for (u64 n = 0; n < 61; ++n) {
      std::vector<std::function<u64(u64)>> keyings = {
          [](u64) { return u64{7}; }, [](u64 i) { return (i * 7 + 3) % 3; },
          [](u64 i) { return (i * 7 + 3) % 50; }, [n](u64 i) { return n - i; }};
      for (auto& key : keyings) {
        std::vector<Rec> l;
        for (u64 i = 0; i < n; ++i) l.emplace_back(key(i), i);
        ok = ok && sortOk(P, l);
      }
    }
    report(ok, "sort/" + name,
           "n <= 60, 4 key patterns: = stable sort, reads = writes = ceil(n/B)(1 + clog_k ceil(n/M)), "
           "peak = min(n, M), held 0");
  }
  const Machine m6{6, 2, 2, 2}, m8{8, 2, 3, 2}, m4{4, 1, 3, 3};
  report(passes(m6, 60) == 5 && passes(m8, 60) == 3 && passes(m4, 60) == 4, "sort/levels",
         "n = 60 needs 4 merge levels on M=6 and 2 on M=8,k=3");
  std::vector<Rec> l;
  for (u64 i = 0; i < 30; ++i) l.emplace_back(i % 3, i);
  Device d(m6);
  auto s = d.ofList(l);
  d.sortBy([](const Rec& r) { return r.first; }, s);
  report(d.st.reads == 60 && d.st.writes == 60, "sort/30", "30 records on M=6,B=2: 60 reads and 60 writes");
}

// ---------------- ExtCCTest/DeviceJoin.lean ----------------

using Joined = std::pair<Rec, std::optional<Rec>>;

// `sortedKeys seed n range`: keys sorted, each with its position.
static std::vector<Rec> sortedKeys(u64 seed, u64 n, u64 range) {
  std::vector<u64> keys;
  for (u64 i = 0; i < n; ++i) keys.push_back((seed * 7919 + i * i * 31 + i * 17) % range);
  std::stable_sort(keys.begin(), keys.end());
  std::vector<Rec> out;
  for (u64 i = 0; i < n; ++i) out.emplace_back(keys[i], i);
  return out;
}

static std::vector<Joined> joinLaw(const std::vector<Rec>& as, const std::vector<Rec>& bs) {
  std::vector<Joined> out;
  for (const Rec& a : as) {
    std::optional<Rec> m;
    for (const Rec& b : bs)
      if (b.first == a.first) { m = b; break; }
    out.emplace_back(a, m);
  }
  return out;
}

struct JoinRun {
  std::vector<Joined> out;
  DevStats st;
};
static JoinRun runJoin(const Machine& P, const std::vector<Rec>& as, const std::vector<Rec>& bs) {
  Device d(P);
  auto s = d.ofList(as);
  auto t = d.ofList(bs);
  auto fst = [](const Rec& r) { return r.first; };
  auto u = d.mergeJoin<Joined>(fst, fst, [](const Rec& a, const std::optional<Rec>& b) { return Joined{a, b}; }, s, t);
  return {u.data, d.st};
}

static bool joinOk(const Machine& P, const std::vector<Rec>& as, const std::vector<Rec>& bs) {
  JoinRun r = runJoin(P, as, bs);
  u64 a = P.scan(as.size()), b = P.scan(bs.size());
  return r.out == joinLaw(as, bs) && r.st.reads <= a + b && r.st.writes == a &&
         r.st.reads + r.st.writes + r.st.skips == a + b + a && r.st.held == 0 && r.st.peak <= 3 * P.B;
}

static std::vector<Rec> spaced(u64 n, u64 step, u64 offset, u64 rep) {
  std::vector<Rec> out;
  for (u64 i = 0; i < n; ++i)
    for (u64 r = 0; r < rep; ++r) out.emplace_back(i * step + offset, out.size());
  return out;
}

static void joinTests() {
  const std::vector<std::pair<std::string, Machine>> ms = {
      {"M=6,B=2", {6, 2, 2, 2}}, {"M=9,B=3", {9, 3, 2, 2}}, {"M=3,B=1", {3, 1, 2, 2}}};
  for (auto& [name, P] : ms) {
    bool ok = true;
    for (u64 na = 0; na < 13; ++na)
      for (u64 nb = 0; nb < 13; ++nb)
        for (u64 range : {1, 3, 8})
          for (u64 seed : {0, 1}) ok = ok && joinOk(P, sortedKeys(seed, na, range), sortedKeys(seed + 5, nb, range));
    report(ok, "join/" + name,
           "|as|, |bs| < 13, key ranges 1/3/8, 2 seeds: first-match law, reads <= charge, writes = scan |as|, "
           "reads + writes + skips = charge, peak <= 3B");
  }
  const Machine j6{6, 2, 2, 2}, j9{9, 3, 2, 2};
  bool ok = joinOk(j6, spaced(6, 2, 0, 2), spaced(6, 2, 1, 1));
  for (auto& [a, m] : joinLaw(spaced(6, 2, 0, 2), spaced(6, 2, 1, 1))) ok = ok && !m;
  report(ok, "join/no-match", "even keys against odd keys: checks hold, nothing matches");
  ok = joinOk(j6, spaced(5, 1, 0, 3), spaced(5, 1, 0, 2)) && joinOk(j9, spaced(7, 1, 0, 2), spaced(7, 1, 0, 3));
  for (auto& [a, m] : joinLaw(spaced(5, 1, 0, 3), spaced(5, 1, 0, 2))) ok = ok && m.has_value();
  report(ok, "join/all-match", "duplicates on both sides: each a meets the first b of its key");
  ok = joinOk(j6, {}, spaced(4, 1, 0, 1)) && joinOk(j6, spaced(4, 1, 0, 1), {}) && joinOk(j6, {}, {});
  report(ok, "join/empty", "empty as, empty bs, both empty");
  JoinRun r = runJoin(j6, {}, spaced(4, 1, 0, 1));
  report(r.st.reads == 0 && r.st.writes == 0 && r.st.skips == 2, "join/empty-as", "empty as: bs not read, 2 skips");
  r = runJoin(j6, spaced(4, 1, 0, 1), spaced(8, 1, 100, 1));
  report(r.st.reads == 3 && r.st.writes == 2 && r.st.skips == 3, "join/early-stop",
         "every a key below every b key: only bs's first block read, 3 skips");
}

// ---------------- ExtCCTest/DeviceCC.lean ----------------

// The proof model's cost with the device tables: `deviceUpper` (sort: 2 scans per pass;
// merge-join reads all of bs) and `deviceLower` (merge-join reads as and at most bs's first
// block). Subclasses `Model`, changing only those charges.
struct DeviceTableModel : Model {
  bool lower;
  DeviceTableModel(Machine P, bool lower) : Model(P), lower(lower) {}
  template <class T, class K>
  std::vector<T> sortBy(K key, const std::vector<T>& s) {
    u64 before = time;
    auto t = Model::sortBy(key, s);
    time = before + 2 * P.scan(s.size()) * (1 + clog(P.k, ceilDiv(s.size(), P.M)));
    return t;
  }
  template <class R, class A, class Bt, class KA, class KB, class F>
  std::vector<R> mergeJoin(KA keyA, KB keyB, F f, const std::vector<A>& as, const std::vector<Bt>& bs) {
    u64 before = time;
    auto out = Model::template mergeJoin<R>(keyA, keyB, f, as, bs);
    if (lower)
      time = before + P.scan(as.size()) + (as.size() > 0 && bs.size() > 0 ? 1 : 0) + P.scan(as.size());
    return out;
  }
};

struct CCRun {
  bool ok;
  u64 lo, devT, hi, skips;
};

// `runOne`: device forest = list (model) forest, transfers <= charge, lo <= transfers <= hi,
// hi = charge when c = 2, held 0, peak <= M, transfers + skips = hi; plus the oracle.
static CCRun runOne(const Machine& P, const std::vector<Edge>& E) {
  Device d(P);
  auto s = d.ofList(E);
  CCConfig cfg;
  auto F = cc(d, s, cfg);
  u64 devT = d.st.reads + d.st.writes;
  Model m(P);
  CCConfig c1;
  auto Fm = cc(m, E, c1);
  DeviceTableModel lo(P, true), hi(P, false);
  CCConfig c2, c3;
  cc(lo, E, c2);
  cc(hi, E, c3);
  bool ok = F.data == Fm && devT <= m.time && lo.time <= devT && devT <= hi.time && (P.c != 2 || hi.time == m.time) &&
            d.st.held == 0 && d.st.peak <= P.M && devT + d.st.skips == hi.time &&
            (P.c != 2 || devT + d.st.skips == m.time) && checkForest(E, F.data).ok;
  return {ok, lo.time, devT, hi.time, d.st.skips};
}

static void ccTests() {
  const Machine c3{3, 1, 2, 2}, c6{6, 2, 2, 2}, c8{8, 2, 3, 2}, c9{9, 3, 2, 3};
  auto suite = randomGraphSuite(30);
  struct Pin {
    std::string name;
    Machine P;
    u64 lo, dv, hi;
  };
  // Totals pinned in ExtCCTest/DeviceCC.lean (`suiteOk`).
  for (const Pin& p : {Pin{"M=3,B=1", c3, 68295, 71245, 72197}, Pin{"M=6,B=2", c6, 23820, 24910, 25200},
                       Pin{"M=8,B=2,k=3", c8, 17542, 18486, 18710}, Pin{"M=9,B=3,c=3", c9, 11019, 11543, 11665}}) {
    bool ok = true;
    u64 lo = 0, dv = 0, hi = 0;
    for (auto& E : suite) {
      CCRun r = runOne(p.P, E);
      ok = ok && r.ok;
      lo += r.lo; dv += r.devT; hi += r.hi;
    }
    report(ok && lo == p.lo && dv == p.dv && hi == p.hi, "cc/suite " + p.name,
           "randomGraphSuite 30: per-graph checks, totals (lower, device, upper) = (" + std::to_string(lo) + ", " +
               std::to_string(dv) + ", " + std::to_string(hi) + "), Lean pins (" + std::to_string(p.lo) + ", " +
               std::to_string(p.dv) + ", " + std::to_string(p.hi) + ")");
  }
  u64 ch = 0;
  for (auto& E : suite) {
    Model m(c9);
    CCConfig cfg;
    cc(m, E, cfg);
    ch += m.time;
  }
  report(ch == 14028, "cc/charge-c3", "charge over the suite with c = 3: " + std::to_string(ch) + " (Lean pins 14028)");
  bool ok = true;
  for (u64 seed : {0, 1, 2}) ok = ok && runOne(c3, randomGraph(seed, 100, 300)).ok && runOne(c9, randomGraph(seed, 60, 300)).ok;
  report(ok, "cc/300", "300-edge random graphs on M=3,B=1 and M=9,B=3: all checks");
  u64 skips = 0;
  for (auto& E : suite) skips += runOne(c3, E).skips;
  report(skips == 72197 - 71245, "cc/skips", "skips over the suite on M=3,B=1 = upper - device = " + std::to_string(skips));
}

// ---------------- exact counters against the Lean device (lean/DumpOps.lean) ----------------

static std::string statsStr(const DevStats& st) {
  return std::to_string(st.reads) + " " + std::to_string(st.writes) + " " + std::to_string(st.held) + " " +
         std::to_string(st.peak) + " " + std::to_string(st.skips);
}

// The same lines as lean/DumpOps.lean, from the C++ device.
static void dumpOps() {
  const std::vector<Machine> machines = {{6, 2, 2, 2}, {9, 3, 2, 2}, {3, 1, 2, 2}, {8, 2, 3, 2}};
  std::vector<std::pair<std::string, std::function<std::optional<u64>(u64)>>> fms = {
      {"some", [](u64 x) { return std::optional<u64>(x); }},
      {"evens", [](u64 x) { return x % 2 == 0 ? std::optional<u64>(x / 2) : std::nullopt; }},
      {"none", [](u64) { return std::optional<u64>(); }},
      {"drop1mod3", [](u64 x) { return x % 3 == 1 ? std::nullopt : std::optional<u64>(x); }}};
  std::vector<std::pair<std::string, std::vector<Edge>>> graphs;
  for (u64 seed = 0; seed < 10; ++seed) {
    std::string t = std::to_string(seed);
    graphs.push_back({"rg" + t + "a", randomGraph(seed, 5, seed % 9)});
    graphs.push_back({"rg" + t + "b", randomGraph(seed, 12, seed % 25 + 5)});
    graphs.push_back({"rg" + t + "c", randomGraph(seed, 40, seed % 33 + 8)});
  }
  graphs.push_back({"rg300s0", randomGraph(0, 100, 300)});
  graphs.push_back({"rg300s1", randomGraph(1, 60, 300)});
  graphs.push_back({"grid6", generate(Family::grid(6, 6), 0)});
  graphs.push_back({"path50", generate(Family::path(50), 1)});
  graphs.push_back({"cubes", generate(Family::cubes(2, 4, 4, 1), 0)});
  graphs.push_back({"gnm", generate(Family::gnm(40, 100), 1)});
  graphs.push_back({"gridNoPerm", generate(Family::grid(5, 7), 2, false)});
  auto line = [](const std::string& head, const DevStats& st, const std::string& out) {
    std::printf("%s : %s | %s\n", head.c_str(), statsStr(st).c_str(), out.c_str());
  };
  for (const Machine& P : machines) {
    std::string tag = "M" + std::to_string(P.M) + "B" + std::to_string(P.B) + "k" + std::to_string(P.k);
    for (auto& [fname, f] : fms)
      for (u64 n = 0; n < 20; ++n) {
        Device d(P);
        auto s = d.ofList(range(n));
        auto t = d.filterMap<u64>(f, s);
        line("filterMap " + tag + " " + fname + " " + std::to_string(n), d.st, std::to_string(t.length()));
      }
    for (u64 n = 0; n < 20; ++n) {
      Device d(P);
      auto s = d.ofList(range(n));
      auto [a, b] = d.split(s);
      line("split " + tag + " " + std::to_string(n), d.st, std::to_string(a.length() + b.length()));
    }
    for (u64 a = 0; a < 10; ++a)
      for (u64 b = 0; b < 10; ++b) {
        Device d(P);
        auto s = d.ofList(range(a));
        auto t = d.ofList(range(b));
        auto u = d.append(s, t);
        line("append " + tag + " " + std::to_string(a) + " " + std::to_string(b), d.st, std::to_string(u.length()));
      }
    for (u64 n = 0; n <= P.M; ++n) {
      Device d(P);
      auto s = d.ofList(range(n));
      auto l = d.load(s);
      line("load " + tag + " " + std::to_string(n), d.st, std::to_string(l.size()));
    }
    for (u64 n = 0; n < 20; ++n) {
      Device d(P);
      auto s = d.store(range(n));
      line("store " + tag + " " + std::to_string(n), d.st, std::to_string(s.length()));
    }
    for (u64 n = 0; n < 40; ++n) {
      std::vector<std::pair<std::string, std::function<u64(u64)>>> keyings = {
          {"const", [](u64) { return u64{7}; }}, {"mod3", [](u64 i) { return (i * 7 + 3) % 3; }},
          {"mod50", [](u64 i) { return (i * 7 + 3) % 50; }}, {"desc", [n](u64 i) { return n - i; }}};
      for (auto& [kname, key] : keyings) {
        std::vector<Rec> l;
        for (u64 i = 0; i < n; ++i) l.emplace_back(key(i), i);
        Device d(P);
        auto s = d.ofList(l);
        auto t = d.sortBy([](const Rec& r) { return r.first; }, s);
        line("sort " + tag + " " + kname + " " + std::to_string(n), d.st, std::to_string(t.length()));
      }
    }
    for (u64 na = 0; na < 13; ++na)
      for (u64 nb = 0; nb < 13; ++nb)
        for (u64 rng : {1, 3, 8})
          for (u64 seed : {0, 1}) {
            JoinRun r = runJoin(P, sortedKeys(seed, na, rng), sortedKeys(seed + 5, nb, rng));
            line("join " + tag + " " + std::to_string(na) + " " + std::to_string(nb) + " " + std::to_string(rng) + " " +
                     std::to_string(seed),
                 r.st, std::to_string(r.out.size()));
          }
    for (auto& [gname, E] : graphs) {
      Device d(P);
      auto s = d.ofList(E);
      CCConfig cfg;
      auto F = cc(d, s, cfg);
      std::string arcs;
      for (const Edge& e : F.data) arcs += (arcs.empty() ? "" : " ") + std::to_string(e.first) + " " + std::to_string(e.second);
      line("cc " + tag + " " + gname, d.st, arcs);
    }
  }
}

int main(int argc, char** argv) {
  if (argc == 2 && std::string(argv[1]) == "dump-ops") {
    dumpOps();
    return 0;
  }
  deviceTests();
  oracleTests();
  sortTests();
  joinTests();
  ccTests();
  if (failures) std::printf("%d unit checks FAILED\n", failures);
  return failures ? 1 : 0;
}
