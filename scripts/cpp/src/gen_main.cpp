// `gen`: print generated graphs and the `main` sweep's specs, in the same format as
// `lean/DumpEdges.lean`, so the two can be compared byte for byte.
//
//   gen edges FAMILY P1 .. Pk SEED PERMUTE   one `u v` per line
//   gen specs                                `family,params,permute,seed,M,B,k,c` per spec
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>

#include "specs.hpp"
#include "workload.hpp"

using namespace extcc;

static int usage() {
  std::fprintf(stderr, "usage: gen edges FAMILY P.. SEED PERMUTE | gen specs\n");
  return 1;
}

int main(int argc, char** argv) {
  std::vector<std::string> a(argv + 1, argv + argc);
  if (a.size() == 1 && a[0] == "specs") {
    for (const Spec& s : mainSweep()) std::printf("%s\n", s.key().c_str());
    return 0;
  }
  if (a.size() < 4 || a[0] != "edges") return usage();
  std::vector<u64> nums;
  for (std::size_t i = 2; i + 2 < a.size(); ++i) nums.push_back(std::strtoull(a[i].c_str(), nullptr, 10));
  u64 seed = std::strtoull(a[a.size() - 2].c_str(), nullptr, 10);
  bool permute = a.back() == "true";
  const std::string& fam = a[1];
  Family f = Family::path(0);
  if (fam == "gnm" && nums.size() == 2) f = Family::gnm(nums[0], nums[1]);
  else if (fam == "grid" && nums.size() == 2) f = Family::grid(nums[0], nums[1]);
  else if (fam == "cubes" && nums.size() == 4) f = Family::cubes(nums[0], nums[1], nums[2], nums[3]);
  else if (fam == "path" && nums.size() == 1) f = Family::path(nums[0]);
  else return usage();
  std::string out;
  for (const Edge& e : generate(f, seed, permute)) {
    out += std::to_string(e.first);
    out += ' ';
    out += std::to_string(e.second);
    out += '\n';
  }
  std::fwrite(out.data(), 1, out.size(), stdout);
  return 0;
}
