# Unofficial: C++ timing of the `main` sweep

**These numbers are not part of the project's results.** They come from an exploratory C++
port of `cc` and the simulated device. Claude wrote the port in a background session, and
it was not reviewed. Its code is in `scripts/cpp/` on this branch (`cpp-port`), which is
kept separate from `main`. Nothing here is machine-checked. The official benchmark data is
`../main.csv` (see `../README.md`).

## Files

- `cpp-main.csv`: one row per run of `main`, in the same order as `../main.csv`.
- `cpp-main-load.txt`: `uptime` before and after the timing pass.

## Columns

- `family,params,permute,seed,edges,M,B,k,c`: identify the run, as in `../main.csv`.
- `arcs,reads,writes,skips,peak`: the C++ device's counts for the run.
- `countsOk`: whether those counts equal `../main.csv`'s row. It is `true` on all 656 rows.
- `msDevice`: copied from `../main.csv`. It is the compiled Lean device's time, in whole
  milliseconds.
- `usCpp1,usCpp2,usCpp3`: three back-to-back C++ timings of the run, in microseconds.
- `usCppMedian`: the median of the three. `msCpp` is the same value in milliseconds.

## What was measured

- **Timed span.** The C++ timer covers the same span as `msDevice` in
  `scripts/bench/Bench.lean` (`timeIt` around `deviceRun`): it starts before the input is
  put on the device with `ofList`, runs through `cc`, and ends after the forest's length is
  read. Generating the graph is outside the span.
- **How it was run.** One sequential pass, one run at a time on one thread, built with
  `-O2` (Apple clang 21), on 2026-11-29 on the same machine as `../main.csv`.
- **Load.** The load average was 2.79 before the pass and 2.49 after. The load during the
  Lean run is not recorded, so a busy machine then would inflate the speedup.

## What the port checked (unofficial)

- The C++ device reproduced every count column of `../main.csv` on all 656 rows.
- It also matched the Lean device's per-operation counters exactly on small machines.
- These checks are the port's own test suite (`make -C scripts/cpp test` on `cpp-port`).

## Summary

- **Whole sweep.** Lean took 264.2 s and C++ 33.6 s (sum of medians), about 7.9×.
- **Per run.** 141 rows have `msDevice` < 10 ms and are excluded, because whole-millisecond
  readings are too coarse there. Over the other 515 rows, `msDevice / usCppMedian` has a
  median of 7.8 (range 4.8–10.6).
- **Why only about 8×.** The port keeps the Lean device's per-record bookkeeping, so it
  runs the same simulation, not a faster algorithm.
