// One benchmark run (port of `Bench.measure`, without timing): generate the graph, run cc
// on the device, the proof model's charge, the bounds and the sanity field.
#pragma once

#include <fstream>
#include <map>
#include <sstream>
#include <string>
#include <vector>

#include "cc.hpp"
#include "cost.hpp"
#include "device.hpp"
#include "specs.hpp"

namespace extcc {

// Bench computes the charge only up to this |E| (`defaultChargeLimit`); the CSV leaves it
// empty above. The C++ computes it for every run (`chargeAll`).
constexpr u64 chargeLimit = 1u << 14;

struct Row {
  Spec spec;
  u64 edges = 0, closedD = 0, arcs = 0, reads = 0, writes = 0, skips = 0, peak = 0;
  u64 chargeAll = 0;  // the model's charge, computed on every run
  u64 bound = 0, closed = 0, sortE = 0, scanE = 0;
  std::string status = "ok", sanity;
  std::vector<Edge> forest;  // device output
  bool modelForestEqual = false;  // device forest == model forest, as lists

  bool charged() const { return edges <= chargeLimit; }
};

// `Bench.sanity`, with the charge present only when `charged`.
inline std::string sanity(u64 M, u64 c, u64 transfers, u64 skips, u64 peak, bool hasCharge, u64 ch,
                          u64 bound, u64 closed) {
  std::vector<std::pair<bool, std::string>> checks = {
      {!hasCharge || transfers <= ch, "transfers>charge"},
      {!hasCharge || c != 2 || transfers + skips == ch, "transfers+skips≠charge"},
      {!hasCharge || ch <= bound, "charge>ccBound"},
      {transfers <= bound, "transfers>ccBound"},
      {bound <= closed, "ccBound>closed"},
      {peak <= M, "peak>M"}};
  std::string bad;
  for (auto& [ok, msg] : checks)
    if (!ok) bad += (bad.empty() ? "" : ";") + msg;
  return bad.empty() ? "ok" : bad;
}

// cc on the device from zero counts (input put on the device with the uncharged `ofList`).
inline DevStream<Edge> deviceRun(const Machine& P, const std::vector<Edge>& E, DevStats& st,
                                 CCConfig cfg = {}) {
  Device dev(P);
  auto s = dev.ofList(E);
  auto F = cc(dev, s, cfg);
  st = dev.st;
  return F;
}

inline u64 modelCharge(const Machine& P, const std::vector<Edge>& E, std::vector<Edge>* forest) {
  Model m(P);
  CCConfig cfg;
  auto F = cc(m, E, cfg);
  if (forest) *forest = std::move(F);
  return m.time;
}

inline Row measure(const Spec& s) {
  Row r;
  r.spec = s;
  Machine P{s.M, s.B, s.k, s.c};
  if (!P.valid()) { r.status = "invalid machine"; r.sanity = "error"; return r; }
  std::vector<Edge> E = generate(s.family, s.seed, s.permute);
  u64 n = E.size();
  r.edges = n;
  r.closedD = P.closedD(n);
  r.bound = P.ccBound(n);
  r.closed = P.closedForm(n);
  r.sortE = P.sort(n);
  r.scanE = P.scan(n);
  DevStats st;
  try {
    r.forest = deviceRun(P, E, st).data;
  } catch (const DevError& e) {
    r.status = std::string("device error: ") + e.what();
    r.sanity = "error";
    return r;
  }
  r.reads = st.reads; r.writes = st.writes; r.skips = st.skips; r.peak = st.peak;
  r.arcs = r.forest.size();
  std::vector<Edge> mf;
  r.chargeAll = modelCharge(P, E, &mf);
  r.modelForestEqual = mf == r.forest;
  r.sanity = sanity(P.M, P.c, r.reads + r.writes, r.skips, r.peak, r.charged(), r.chargeAll, r.bound,
                    r.closed);
  return r;
}

// ---- CSV ----

// A CSV file as rows of column name -> field (no quoting; Bench writes none).
inline std::vector<std::map<std::string, std::string>> readCsv(const std::string& path) {
  std::ifstream in(path);
  std::vector<std::map<std::string, std::string>> rows;
  std::string line;
  std::vector<std::string> header;
  auto splitLine = [](const std::string& l) {
    std::vector<std::string> f;
    std::stringstream ss(l);
    std::string x;
    while (std::getline(ss, x, ',')) f.push_back(x);
    if (!l.empty() && l.back() == ',') f.push_back("");
    return f;
  };
  if (!std::getline(in, line)) return rows;
  header = splitLine(line);
  while (std::getline(in, line)) {
    if (line.empty()) continue;
    auto f = splitLine(line);
    std::map<std::string, std::string> row;
    for (std::size_t i = 0; i < header.size(); ++i) row[header[i]] = i < f.size() ? f[i] : "";
    rows.push_back(std::move(row));
  }
  return rows;
}

}  // namespace extcc
