# Mutation check: build variants of src/device.hpp with one hold/release or ordering point
# changed, and report how many lines of tests/lean_ops.txt, unit checks and main.csv rows
# (first LIMIT, default 112) each one changes. Every mutant should be caught by lean-ops.
# Run from scripts/cpp: `make mutants` (about a minute).
import os, shutil, subprocess, sys

SRC = "src"
BASE = "build/mutants"
os.makedirs(BASE, exist_ok=True)

MUTS = {
    "advance_read_before_release": [(
        """    release(r.blkEnd - r.blk);
    if (r.next < numBlocks(r.run.len)) {
      auto [a, b] = readBlock(r.run.start, r.run.len, r.next);""",
        """    u64 oldSize = r.blkEnd - r.blk;
    if (r.next < numBlocks(r.run.len)) {
      auto [a, b] = readBlock(r.run.start, r.run.len, r.next);
      release(oldSize);"""), (
        """    } else {
      r.blk = r.blkEnd = r.pos = 0;""",
        """    } else {
      release(oldSize);
      r.blk = r.blkEnd = r.pos = 0;""")],
    "join_release_as_block_early": [(
        """      auto [a, b] = readBlock(0, as.length(), i);
      for (u64 j = a; j < b; ++j) {
        const A& x = as.data[j];""",
        """      auto [a, b] = readBlock(0, as.length(), i);
      release(b - a);
      for (u64 j = a; j < b; ++j) {
        const A& x = as.data[j];"""), (
        """        else push(w, f(x, std::optional<Bt>()));
      }
      release(b - a);""",
        """        else push(w, f(x, std::optional<Bt>()));
      }""")],
    "push_no_hold_for_last_record": [(
        """    hold(1);
    w.out.push_back(std::move(a));
    w.buf += 1;
    if (w.buf >= P.B) {  // Lean: `if buf.size < B then keep else write and release`
      writeBlock();
      release(w.buf);
      w.buf = 0;
    }""",
        """    w.out.push_back(std::move(a));
    w.buf += 1;
    if (w.buf >= P.B) {
      writeBlock();
      release(w.buf - 1);
      w.buf = 0;
    } else hold(1);""")],
    "join_read_bs_even_if_as_empty": [(
        "if (as.length() > 0 && bs.length() > 0) {", "if (bs.length() > 0) {")],
    "sort_ties_to_later_run": [(
        "if (best == rs.size() || ka < kb)", "if (best == rs.size() || ka <= kb)")],
    "formRuns_release_per_block": [(
        """      auto [a, b] = readBlock(0, n, i);
      bufLen += b - a;""",
        """      auto [a, b] = readBlock(0, n, i);
      release(b - a);
      bufLen += b - a;"""), (
        """      for (u64 j = 0; j < ceilDiv(bufLen, P.B); ++j) writeBlock();
      release(bufLen);""",
        """      for (u64 j = 0; j < ceilDiv(bufLen, P.B); ++j) writeBlock();""")],
}

only = sys.argv[1:] or list(MUTS)
missed = []
for name in only:
    d = os.path.join(BASE, name)
    os.makedirs(d, exist_ok=True)
    for f in os.listdir(SRC):
        shutil.copy(os.path.join(SRC, f), d)
    p = os.path.join(d, "device.hpp")
    s = open(p).read()
    for old, new in MUTS[name]:
        assert old in s, (name, old)
        s = s.replace(old, new)
    open(p, "w").write(s)
    exe = {}
    for tool in ["unit", "check_main"]:
        out = os.path.join(d, tool)
        subprocess.run(["clang++", "-std=c++20", "-O2", "-o", out, os.path.join(d, tool + "_main.cpp" if tool == "unit" else "check_main.cpp"),
                        os.path.join(d, "workload.cpp"), os.path.join(d, "specs.cpp")], check=True)
        exe[tool] = out
    dump = subprocess.run([exe["unit"], "dump-ops"], capture_output=True, text=True).stdout.splitlines()
    ref = open("tests/lean_ops.txt").read().splitlines()
    ndiff = sum(1 for a, b in zip(dump, ref) if a != b) + abs(len(dump) - len(ref))
    unit = subprocess.run([exe["unit"]], capture_output=True, text=True).stdout
    nfail = unit.count("FAIL ")
    main = subprocess.run([exe["check_main"], "--jobs", "4", "--limit", str(int(os.environ.get("LIMIT", "112")))],
                          capture_output=True, text=True).stdout
    csvline = [l for l in main.splitlines() if "main/csv" in l]
    print(f"{'caught' if ndiff else 'MISSED'} {name}: lean-ops lines differing = {ndiff}/{len(ref)}; "
          f"unit FAIL = {nfail}; {csvline[0] if csvline else main[-300:]}")
    if not ndiff:
        missed.append(name)
print(("PASS" if not missed else "FAIL") + f" mutants: {len(only) - len(missed)}/{len(only)} caught by lean-ops")
sys.exit(1 if missed else 0)
