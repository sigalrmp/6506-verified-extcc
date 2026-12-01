// `check_main`: reproduce every row of data/bench/main.csv (copy in tests/main.csv) with
// the C++ device, and check each run's forest with the union-find oracle.
//
//   check_main [--csv FILE] [--jobs N] [--orders] [--limit N] [--only ROW]
//
// Per row: the spec matches; `edges`, `closedD`, `arcs`, `reads`, `writes`, `transfers`,
// `skips`, `peak`, `ccBound`, `closed`, `sortE`, `scanE`, `status`, `sanity` are equal to
// the CSV's, and `charge` where the CSV has one. Also on every run (beyond the CSV): the
// device's forest equals the model's forest as a list; the oracle accepts it; the sanity
// relations hold with the model's charge (computed for every size); and with `--orders`,
// running cc with the base case's arcs reversed and shuffled before `store` gives the same
// counters and the same forest as a set. Runs go over `--jobs` threads (counts do not
// depend on it); rows are compared in CSV order.
#include <algorithm>
#include <atomic>
#include <cstdio>
#include <cstdlib>
#include <mutex>
#include <string>
#include <thread>
#include <vector>

#include "bench.hpp"
#include "oracle.hpp"

using namespace extcc;

struct Result {
  Row row;
  std::vector<std::string> mismatches;  // CSV columns that differ
  OracleResult oracle;
  bool sanityAllOk = true;  // sanity with the model's charge on every run
  bool ordersOk = true;
  bool ran = false;
  bool orderVaried = false;  // some variant's forest list differs from Lean order's (not vacuous)
  std::string ordersWhy;
};

static std::string str(u64 v) { return std::to_string(v); }

int main(int argc, char** argv) {
  std::string csv = "tests/main.csv";
  unsigned jobs = std::max(1u, std::thread::hardware_concurrency() / 2);
  bool orders = false;
  std::size_t limit = SIZE_MAX;
  std::size_t only = SIZE_MAX;  // run only this row (0-based), for measuring one run
  for (int i = 1; i < argc; ++i) {
    std::string a = argv[i];
    if (a == "--csv" && i + 1 < argc) csv = argv[++i];
    else if (a == "--jobs" && i + 1 < argc) jobs = std::max(1, std::atoi(argv[++i]));
    else if (a == "--orders") orders = true;
    else if (a == "--limit" && i + 1 < argc) limit = std::strtoull(argv[++i], nullptr, 10);
    else if (a == "--only" && i + 1 < argc) only = std::strtoull(argv[++i], nullptr, 10);
    else { std::fprintf(stderr, "unknown argument %s\n", a.c_str()); return 2; }
  }
  auto rows = readCsv(csv);
  std::vector<Spec> specs = mainSweep();
  if (rows.size() != specs.size()) {
    std::printf("FAIL main/rows: %zu CSV rows, %zu specs\n", rows.size(), specs.size());
    return 1;
  }
  std::size_t total = std::min(limit, specs.size());
  std::vector<Result> results(total);
  std::atomic<std::size_t> next{0};
  std::mutex mu;
  auto worker = [&] {
    for (;;) {
      std::size_t i = next.fetch_add(1);
      if (i >= total) return;
      if (only != SIZE_MAX && i != only) continue;
      const Spec& s = specs[i];
      Result& res = results[i];
      res.ran = true;
      res.row = measure(s);
      const Row& r = res.row;
      const auto& c = rows[i];
      auto cmp = [&](const char* col, const std::string& got) {
        if (c.at(col) != got) res.mismatches.push_back(std::string(col) + " csv=" + c.at(col) + " cpp=" + got);
      };
      std::string key = s.family.name() + "," + s.family.params() + "," + (s.permute ? "true" : "false") +
                        "," + str(s.seed);
      std::string ckey = c.at("family") + "," + c.at("params") + "," + c.at("permute") + "," + c.at("seed");
      if (key != ckey || c.at("M") != str(s.M) || c.at("B") != str(s.B) || c.at("k") != str(s.k) ||
          c.at("c") != str(s.c))
        res.mismatches.push_back("spec");
      cmp("edges", str(r.edges));
      cmp("closedD", str(r.closedD));
      cmp("arcs", str(r.arcs));
      cmp("reads", str(r.reads));
      cmp("writes", str(r.writes));
      cmp("transfers", str(r.reads + r.writes));
      cmp("skips", str(r.skips));
      cmp("peak", str(r.peak));
      cmp("charge", r.charged() ? str(r.chargeAll) : "");
      cmp("ccBound", str(r.bound));
      cmp("closed", str(r.closed));
      cmp("sortE", str(r.sortE));
      cmp("scanE", str(r.scanE));
      cmp("status", r.status);
      cmp("sanity", r.sanity);
      Machine P{s.M, s.B, s.k, s.c};
      std::vector<Edge> E = generate(s.family, s.seed, s.permute);
      res.oracle = checkForest(E, r.forest);
      res.sanityAllOk = sanity(P.M, P.c, r.reads + r.writes, r.skips, r.peak, true, r.chargeAll, r.bound,
                               r.closed) == "ok";
      if (orders) {
        std::vector<Edge> base = r.forest;
        std::sort(base.begin(), base.end());
        DevStats st0{r.reads, r.writes, 0, r.peak, r.skips};
        for (BaseOrder o : {BaseOrder::Reverse, BaseOrder::Shuffle}) {
          CCConfig cfg;
          cfg.order = o;
          cfg.seed = i + 1;
          DevStats st;
          auto F = deviceRun(P, E, st, cfg).data;
          if (F != r.forest) res.orderVaried = true;
          std::sort(F.begin(), F.end());
          if (!(st == st0) || F != base) {
            res.ordersOk = false;
            res.ordersWhy = o == BaseOrder::Reverse ? "reverse" : "shuffle";
          }
        }
      }
      std::lock_guard<std::mutex> lk(mu);
      std::fprintf(stderr, "\r[%zu/%zu]", i + 1, total);
    }
  };
  std::vector<std::thread> pool;
  for (unsigned t = 0; t < jobs; ++t) pool.emplace_back(worker);
  for (auto& t : pool) t.join();
  std::fprintf(stderr, "\n");

  std::size_t csvBad = 0, oracleBad = 0, modelBad = 0, sanityBad = 0, ordersBad = 0, rootMin = 0,
              charged = 0, statusOk = 0, varied = 0;
  std::size_t ranCount = 0;
  for (const Result& res : results) ranCount += res.ran;
  for (std::size_t i = 0; i < total; ++i) {
    const Result& res = results[i];
    if (!res.ran) continue;
    const Spec& s = specs[i];
    std::string id = s.key();
    if (!res.mismatches.empty()) {
      ++csvBad;
      if (csvBad <= 20) {
        std::printf("  row %zu (%s):", i + 2, id.c_str());
        for (auto& m : res.mismatches) std::printf(" [%s]", m.c_str());
        std::printf("\n");
      }
    }
    if (!res.oracle.ok) { ++oracleBad; std::printf("  oracle %s: %s\n", id.c_str(), res.oracle.why.c_str()); }
    if (!res.row.modelForestEqual) { ++modelBad; std::printf("  model forest differs: %s\n", id.c_str()); }
    if (!res.sanityAllOk) { ++sanityBad; std::printf("  sanity (all charges) fails: %s\n", id.c_str()); }
    if (!res.ordersOk) { ++ordersBad; std::printf("  base order %s changes the run: %s\n", res.ordersWhy.c_str(), id.c_str()); }
    if (res.oracle.rootIsMin) ++rootMin;
    if (res.orderVaried) ++varied;
    if (res.row.charged()) ++charged;
    if (res.row.status == "ok") ++statusOk;
  }
  int fail = 0;
  auto report = [&](bool ok, const char* name, const std::string& msg) {
    std::printf("%s %s: %s\n", ok ? "PASS" : "FAIL", name, msg.c_str());
    if (!ok) fail = 1;
  };
  report(csvBad == 0, "main/csv",
         str(ranCount - csvBad) + "/" + str(ranCount) + " rows reproduce every count column of main.csv (" +
             str(charged) + " with a charge)");
  report(oracleBad == 0, "main/oracle",
         str(ranCount - oracleBad) + "/" + str(ranCount) + " forests are star forests whose stars are the components");
  report(modelBad == 0, "main/model-forest",
         str(ranCount - modelBad) + "/" + str(ranCount) + " device forests equal the model's forest as lists");
  report(sanityBad == 0, "main/sanity-all",
         str(ranCount - sanityBad) + "/" + str(ranCount) +
             " runs satisfy every sanity relation with the model's charge (incl. transfers+skips=charge)");
  if (orders)
    report(ordersBad == 0, "main/base-order",
           str(ranCount - ordersBad) + "/" + str(ranCount) +
               " runs: base-case arcs reversed and shuffled give identical counters and forest set (the output "
               "arc order changed in " + str(varied) + " of them)");
  std::printf("info: %zu/%zu runs have every root the smallest vertex of its component; %zu status ok\n",
              rootMin, ranCount, statusOk);
  return fail;
}
