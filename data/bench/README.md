# Benchmark data: `main.csv`

Algorithm CC (`ExtCC/CC.lean`) run on the simulated block device (`ExtCC/Device.lean`)
over synthetic graph families, on seven machines and two merge fan-ins. The harness is
`scripts/bench/Bench.lean`.

## How it is produced

From the repository root:

```
lake build bench
.lake/build/bin/bench sweep main --out data/bench/main.csv
```

`lake exe bench sweep main --out data/bench/main.csv` does the same (it builds first).
The exact charge is computed for |E| ≤ 16384, the default of `--charge-limit`.
`bench sweep main --dry-run` prints the sweep's size without running it.

## One row

One run of `cc` on one graph on one machine. All counts are deterministic; only the two
timing columns change between runs.

| Column | Unit | Meaning |
|---|---|---|
| `family` | | `gnm`, `grid`, `cubes` or `path` (below) |
| `params` | | the family's parameters, `;`-separated |
| `permute` | | always `true`: vertex IDs are randomly permuted |
| `seed` | | 0 or 1; seeds the graph (G(n, m) edges), the permutation and the edge shuffle |
| `edges` | edges | \|E\| |
| `M` | records | memory size |
| `B` | records | block size |
| `k` | | merge fan-in of the sort |
| `c` | | sort constant of the cost model, always 2; enters only the charge and the bounds |
| `closedD` | | d = ⌈log₂⌈\|E\|/M⌉⌉, the closed form's level count, computed from \|E\| and M. Not a measured recursion depth. d ≥ 1 exactly when \|E\| > M |
| `arcs` | arcs | size of the output forest: one arc per vertex that is not its component's root |
| `reads`, `writes` | blocks | block transfers counted by the device during `cc` (putting the input on the device is not counted) |
| `transfers` | blocks | `reads + writes` |
| `skips` | blocks | blocks of a merge-join's second input never read, because the first input ran out. Not transfers: the charge pays for a full scan of that input, and this is the part the device did not do |
| `peak` | records | most records held in device buffers at once. The base case's in-memory lists are not counted |
| `charge` | blocks | the proof model's exact charge for `cc` with `exactCosts` (initial `store` not included). Empty when \|E\| > 16384: the proof model's merge-join is a list lookup, so computing the charge is quadratic in \|E\| |
| `ccBound` | blocks | the recurrence T(\|E\|) of `time_cc_le` (`ccBound` in `ExtCC/Proofs/CCBound.lean`) |
| `closed` | blocks | the closed form (200 + 64·d)·sort(\|E\|) of `time_cc_le_affine` |
| `sortE` | blocks | sort(\|E\|) = c·⌈\|E\|/B⌉·(1 + ⌈log_k⌈\|E\|/M⌉⌉), for normalizing; depends on k |
| `scanE` | blocks | scan(\|E\|) = ⌈\|E\|/B⌉ |
| `msDevice` | ms | wall-clock time of `cc` on the device (compiled code) |
| `msCharge` | ms | wall-clock time of computing `charge`; empty when `charge` is |
| `status` | | `ok`, `invalid machine`, or `device error: …` (commas replaced by `;`) |
| `sanity` | | `ok`, or the failed relations (below), `;`-separated; `error` when `status` is not `ok` |

Times are wall-clock, so machine load or sleep inflates them; counts are unaffected.

## Sanity relations

On every row: `transfers ≤ ccBound`, `ccBound ≤ closed`, `peak ≤ M`.
Only on rows with a `charge`: `transfers ≤ charge`, `charge ≤ ccBound`, and
`transfers + skips = charge` (checked when c = 2, so on every row of this file: with c = 2
the charge is exactly what the device transfers when every merge-join reads its whole
second input).

`charge ≤ ccBound` and `ccBound ≤ closed` are theorems (`time_cc_le` with `exactCosts`,
`ccBound_le_affine`); the relations involving `transfers`, `skips` and `peak` are measured.

## Machines and fan-ins

| M | B | textbook k = M/B − 1 |
|---|---|---|
| 64 | 16 | 3 |
| 256 | 16 | 15 |
| 1024 | 16 | 63 |
| 4096 | 16 | 255 |
| 1024 | 4 | 255 |
| 1024 | 64 | 15 |
| 1024 | 256 | 3 |

The first four vary M at B = 16; the rows with M = 1024 vary B.

Every graph and machine is run with two fan-ins, which form two series:

- **textbook:** rows with `k == M/B - 1` (k changes with M/B);
- **fixed:** rows with `k == 3` (only M and B change).

On M = 64, B = 16 and M = 1024, B = 256 the textbook k is 3, so one row belongs to both
series. The file has 656 rows: 384 per series, 112 shared.

## Graphs

Target sizes m ∈ {2¹², 2¹⁴, 2¹⁶, 2¹⁸}, seeds 0 and 1. Every graph is simple, its vertex IDs
are permuted at random, and its edges are given in random order.

| Family | Instance for target m | Components |
|---|---|---|
| `gnm` | G(n, m): m distinct random edges on n = m/2, m/5, m/10, m/20 vertices, rounded down (densities m/n = 2, 5, 10, 20) | varies |
| `grid` | w × w 4-neighbour grid, w = ⌊√(m/2)⌋ | 1 |
| `cubes` | 16 disjoint w × w generalized grids of distance 1 (edges between vertices at ∞-norm distance 1, i.e. with diagonals), w = ⌊√(m/64)⌋ | 16 |
| `path` | path on m + 1 vertices (m edges) | 1 |

G(n, m) and the path have exactly m edges. Grids and cubes come out slightly below m because
side lengths are rounded down:

| m | grid | edges | cubes | edges |
|---|---|---|---|---|
| 4096 | 45 × 45 | 3960 | 16 × (8 × 8) | 3360 |
| 16384 | 90 × 90 | 16020 | 16 × (16 × 16) | 14880 |
| 65536 | 181 × 181 | 65160 | 16 × (32 × 32) | 62496 |
| 262144 | 362 × 362 | 261364 | 16 × (64 × 64) | 256032 |

For size plots use the `edges` column, not the target m.

## No path runs on M = 4096

There are no `path` rows for M > 1024, so M = 4096 has no path point in either series.
The base case labels vertices by passes over its edges until nothing changes, and on a path
it needs about one pass per step of the path's length, so its CPU time on a path leaf of up
to M edges grows like M². This is CPU time only: in-memory work is not counted, so
transfers do not depend on it. Plots and the report must state that this point is missing.
