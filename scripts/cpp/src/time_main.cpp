// `time_main`: wall-clock time of cc on the C++ device for every run of the `main` sweep,
// sequentially, one run at a time.
//
//   time_main [--reps R] [--out FILE] [--csv tests/main.csv] [--limit N] [--only ROW]
//
// The timed span is the one Bench's `msDevice` times (`Bench.runSpec`: `timeIt` around
// `deviceRun P E`): from before putting the input on the device (`ofList`) to after cc has
// returned and the forest's length has been read; the forest is freed inside the span, as
// Lean drops it once its length is taken. Generating the graph is outside the span, as in
// Bench. Each run is timed R times (default 3) with a steady clock in nanoseconds; the CSV
// has each time and the median, in microseconds. After timing, the counters of the last
// repetition are compared with main.csv (outside the timed span), so a timed run that
// computed something else would show up as `countsOk=false`.
#include <algorithm>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>

#include "bench.hpp"

using namespace extcc;

int main(int argc, char** argv) {
  std::string csv = "tests/main.csv", out = "out/cpp-main.csv";
  int reps = 3;
  std::size_t limit = SIZE_MAX, only = SIZE_MAX;
  for (int i = 1; i < argc; ++i) {
    std::string a = argv[i];
    if (a == "--reps" && i + 1 < argc) reps = std::max(1, std::atoi(argv[++i]));
    else if (a == "--out" && i + 1 < argc) out = argv[++i];
    else if (a == "--csv" && i + 1 < argc) csv = argv[++i];
    else if (a == "--limit" && i + 1 < argc) limit = std::strtoull(argv[++i], nullptr, 10);
    else if (a == "--only" && i + 1 < argc) only = std::strtoull(argv[++i], nullptr, 10);
    else { std::fprintf(stderr, "unknown argument %s\n", a.c_str()); return 2; }
  }
  auto rows = readCsv(csv);
  std::vector<Spec> specs = mainSweep();
  if (rows.size() != specs.size()) { std::fprintf(stderr, "CSV rows != specs\n"); return 1; }
  FILE* f = std::fopen(out.c_str(), "w");
  if (!f) { std::fprintf(stderr, "cannot write %s\n", out.c_str()); return 1; }
  std::fprintf(f, "family,params,permute,seed,edges,M,B,k,c,arcs,reads,writes,skips,peak,countsOk,msDevice");
  for (int r = 0; r < reps; ++r) std::fprintf(f, ",usCpp%d", r + 1);
  std::fprintf(f, ",usCppMedian,msCpp\n");
  std::size_t total = std::min(limit, specs.size()), bad = 0, timed = 0;
  for (std::size_t i = 0; i < total; ++i) {
    if (only != SIZE_MAX && i != only) continue;
    const Spec& s = specs[i];
    Machine P{s.M, s.B, s.k, s.c};
    std::vector<Edge> E = generate(s.family, s.seed, s.permute);  // outside the span
    std::vector<double> us;
    DevStats st;
    u64 arcs = 0;
    for (int r = 0; r < reps; ++r) {
      auto t0 = std::chrono::steady_clock::now();
      {
        Device dev(P);
        auto in = dev.ofList(E);
        CCConfig cfg;
        auto F = cc(dev, in, cfg);
        arcs = F.length();
        st = dev.st;
      }  // the forest and the device's streams are freed here, inside the span
      auto t1 = std::chrono::steady_clock::now();
      us.push_back(std::chrono::duration<double, std::micro>(t1 - t0).count());
    }
    std::vector<double> sorted(us);
    std::sort(sorted.begin(), sorted.end());
    double med = sorted[sorted.size() / 2];
    if (sorted.size() % 2 == 0) med = (sorted[sorted.size() / 2 - 1] + sorted[sorted.size() / 2]) / 2;
    const auto& c = rows[i];
    bool ok = c.at("arcs") == std::to_string(arcs) && c.at("reads") == std::to_string(st.reads) &&
              c.at("writes") == std::to_string(st.writes) && c.at("skips") == std::to_string(st.skips) &&
              c.at("peak") == std::to_string(st.peak) && c.at("edges") == std::to_string(E.size());
    bad += !ok;
    ++timed;
    std::fprintf(f, "%s,%s,%s,%llu,%zu,%llu,%llu,%llu,%llu,%llu,%llu,%llu,%llu,%llu,%s,%s", s.family.name().c_str(),
                 s.family.params().c_str(), s.permute ? "true" : "false", (unsigned long long)s.seed, E.size(),
                 (unsigned long long)s.M, (unsigned long long)s.B, (unsigned long long)s.k, (unsigned long long)s.c,
                 (unsigned long long)arcs, (unsigned long long)st.reads, (unsigned long long)st.writes,
                 (unsigned long long)st.skips, (unsigned long long)st.peak, ok ? "true" : "false",
                 c.at("msDevice").c_str());
    for (double u : us) std::fprintf(f, ",%.1f", u);
    std::fprintf(f, ",%.1f,%.4f\n", med, med / 1000);
    std::fflush(f);
    std::fprintf(stderr, "\r[%zu/%zu]", i + 1, total);
  }
  std::fprintf(stderr, "\n");
  std::fclose(f);
  std::printf("%s %zu runs timed, counters of %zu equal main.csv's; wrote %s\n", bad ? "FAIL" : "PASS", timed,
              timed - bad, out.c_str());
  return bad ? 1 : 0;
}
