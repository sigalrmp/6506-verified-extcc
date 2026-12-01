# Summary of a timing run (out/cpp-main.csv from `time_main`) against Lean's msDevice.
# Speedup = msDevice / (median C++ time). Lean's msDevice is whole milliseconds
# (`IO.monoMsNow`), so its relative error is up to about 1/msDevice; speedup statistics
# use only rows with msDevice >= MIN_MS (default 10), and rows below are counted apart.
# Usage: python3 tests/timing_summary.py out/cpp-main.csv [MIN_MS]
import csv, statistics, sys
from collections import defaultdict

path = sys.argv[1]
min_ms = float(sys.argv[2]) if len(sys.argv) > 2 else 10.0
rows = list(csv.DictReader(open(path)))
lean_total = sum(float(r["msDevice"]) for r in rows)
cpp_total = sum(float(r["usCppMedian"]) for r in rows) / 1000
print(f"runs: {len(rows)}; counters equal main.csv's: {sum(r['countsOk'] == 'true' for r in rows)}")
print(f"total wall time: Lean msDevice {lean_total / 1000:.1f} s, C++ median {cpp_total / 1000:.2f} s, "
      f"ratio {lean_total / cpp_total:.1f}x")

def stats(sp):
    sp = sorted(sp)
    q = lambda p: sp[min(len(sp) - 1, int(p * (len(sp) - 1) + 0.5))]
    return (f"n={len(sp):3d}  min {sp[0]:5.1f}  p10 {q(0.1):5.1f}  median {statistics.median(sp):5.1f}  "
            f"p90 {q(0.9):5.1f}  max {sp[-1]:5.1f}")

timed = [r for r in rows if float(r["msDevice"]) >= min_ms]
print(f"rows with msDevice < {min_ms:g} ms (speedup not measurable): {len(rows) - len(timed)}; "
      f"their Lean total {sum(float(r['msDevice']) for r in rows if float(r['msDevice']) < min_ms):.0f} ms, "
      f"C++ total {sum(float(r['usCppMedian']) for r in rows if float(r['msDevice']) < min_ms) / 1000:.1f} ms")
sp = lambda r: float(r["msDevice"]) * 1000 / float(r["usCppMedian"])
print(f"speedup, all rows with msDevice >= {min_ms:g}:  {stats([sp(r) for r in timed])}")
for key, label in [("family", "family"), ("edges", "|E|"), ("M", "M"), ("B", "B")]:
    groups = defaultdict(list)
    for r in timed:
        g = r[key]
        if key == "family" and g == "gnm":
            n, m = (int(kv.split("=")[1]) for kv in r["params"].split(";"))
            g = f"gnm m/n~{round(m / n)}"
        groups[g].append(sp(r))
    print(f"by {label}:")
    for g in sorted(groups, key=lambda x: (len(x), x) if key != "family" else x):
        print(f"  {g:>14}: {stats(groups[g])}")
groups = defaultdict(list)
for r in timed:
    groups["textbook k" if int(r["k"]) == int(r["M"]) // int(r["B"]) - 1 else "k = 3"].append(sp(r))
print("by fan-in (rows with textbook k = 3 count as textbook):")
for g in sorted(groups):
    print(f"  {g:>14}: {stats(groups[g])}")
spread = [max(float(r[c]) for c in r if c.startswith("usCpp") and c[5:].isdigit()) /
          min(float(r[c]) for c in r if c.startswith("usCpp") and c[5:].isdigit()) for r in rows]
print(f"repetition spread (max/min of the repetitions per run): median {statistics.median(spread):.3f}, "
      f"max {max(spread):.3f}")
