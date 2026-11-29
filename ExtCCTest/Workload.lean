module

import Workload
meta import Workload
import ExtCCTest.Oracle
meta import ExtCCTest.Oracle

/-!
# Tests: the workload generators

`randomGraph`, `randomGraphSuite`, `randomRecords`, and the benchmark graph families:
edge counts against closed formulas, simple graphs, vertex range, the shuffled edges are
the family's own, permutation preserves degrees, component counts against the oracle,
reproducibility, and the shuffle and permutation helpers.
-/

-- The generator is reproducible and gives the requested number of edges.
#guard randomGraph 7 10 20 == randomGraph 7 10 20
#guard (randomGraph 7 10 20).length == 20
#guard randomGraph 7 10 20 != randomGraph 8 10 20

/-- The generator with plain (non-tail) recursion, consing each edge onto the rest:
`randomGraph` must give the same edges in the same order. -/
def randomGraphRef (seed n m : Nat) (scale : Nat := 1) (offset : Nat := 0) :
    List (Nat × Nat) :=
  let rec go (s : Nat) : Nat → List (Nat × Nat)
    | 0 => []
    | k + 1 =>
      let s₁ := lcg s
      let s₂ := lcg s₁
      ((s₁ / 2 ^ 33) % n * scale + offset, (s₂ / 2 ^ 33) % n * scale + offset) :: go s₂ k
  go (lcg (seed + 1)) m

-- Same edges, in the same order, as the reference (with and without scale and offset).
#guard (List.range 40).all fun seed => (List.range 30).all fun m =>
  randomGraph seed (1 + seed % 13) m == randomGraphRef seed (1 + seed % 13) m &&
    randomGraph seed (1 + seed % 13) m 1000 7 == randomGraphRef seed (1 + seed % 13) m 1000 7
#guard randomGraph 3 50 2000 == randomGraphRef 3 50 2000

-- The suite has three graphs per seed, the third of 8 + (seed % 33) edges on 40 vertices.
#guard (randomGraphSuite 4).length == 12
#guard (randomGraphSuite 4)[11]! == randomGraph 3 40 11

-- Records: reproducible, the requested count, indices in order, keys below the range.
#guard randomRecords 5 100 10 == randomRecords 5 100 10
#guard (randomRecords 5 100 10).map (·.2) == List.range 100
#guard (randomRecords 5 100 10).all (·.1 < 10)
#guard randomRecords 5 100 1000 != randomRecords 6 100 1000

/-! ## Benchmark graph families -/

/-- Lexicographic order on edges. -/
def lexLe (a b : Nat × Nat) : Bool :=
  a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2)

/-- Each edge as `(min, max)`, sorted lexicographically: the edge set, for comparisons. -/
def canon (E : List (Nat × Nat)) : List (Nat × Nat) :=
  (E.map fun e => (min e.1 e.2, max e.1 e.2)).mergeSort lexLe

/-- No loops and no repeated (undirected) edges. -/
def isSimple (E : List (Nat × Nat)) : Bool :=
  let c := canon E
  c.all (fun e => e.1 < e.2) && (c.zip c.tail).all fun p => p.1 != p.2

/-- Sorted degree sequence. -/
def degrees (E : List (Nat × Nat)) : List Nat :=
  let vs := (E.flatMap fun e => [e.1, e.2]).mergeSort (· ≤ ·)
  let rec go (prev : Option Nat) (k : Nat) (acc : List Nat) : List Nat → List Nat
    | [] => (match prev with | some _ => k :: acc | none => acc)
    | v :: rest =>
      if prev == some v then go prev (k + 1) acc rest
      else go (some v) 1 (match prev with | some _ => k :: acc | none => acc) rest
  (go none 0 [] vs).mergeSort (· ≤ ·)

-- The helpers themselves.
#guard degrees [(0, 1), (1, 2), (2, 3)] == [1, 1, 2, 2]
#guard degrees [] == []
#guard !isSimple [(1, 2), (2, 1)] && !isSimple [(3, 3)] && isSimple [(2, 1), (1, 3)]
#guard canon [(2, 1), (0, 5), (1, 0)] == [(0, 1), (0, 5), (1, 2)]

/-- Edge count of the `w × h` generalized grid of distance `d`, for `d < w` and `d < h`:
half the number of ordered pairs at ∞-distance ≤ d, (Σ_dx (w − |dx|))·(Σ_dy (h − |dy|))
minus the `w·h` pairs at distance 0. -/
def ggridCount (w h d : Nat) : Nat :=
  (((2 * d + 1) * w - d * (d + 1)) * ((2 * d + 1) * h - d * (d + 1)) - w * h) / 2

-- The formula on a hand-counted case: the 3 × 3 grid with diagonals has 6 + 6 + 8 edges.
#guard ggridCount 3 3 1 == 20

/-- Small instances of every family, with the expected number of edges and of components
(`none`: not checked). -/
def smallFamilies : List (Family × Nat × Option Nat) :=
  [(.gnm 30 60, 60, none), (.gnm 50 250, 250, none),
   (.grid 5 7, 4 * 7 + 5 * 6, some 1), (.grid 1 6, 5, some 1),
   (.cubes 3 4 5 1, 3 * ggridCount 4 5 1, some 3), (.cubes 2 6 6 2, 2 * ggridCount 6 6 2, some 2),
   (.path 40, 39, some 1), (.path 1, 0, some 0)]

/-- Every combination of seed and permutation for the small instances. -/
def smallRuns : List (Family × Nat × Option Nat × Nat × Bool) :=
  smallFamilies.flatMap fun (f, m, c) => (List.range 3).flatMap fun seed =>
    [true, false].map fun p => (f, m, c, seed, p)

-- 8 instances × 3 seeds × 2 permutation settings.
#guard smallRuns.length == 48

-- The expected number of edges.
#guard smallRuns.all fun (f, m, _, seed, p) => (generate f seed p).length == m

-- Simple graphs, vertices in `{0, …, n-1}`.
#guard smallRuns.all fun (f, _, _, seed, p) =>
  let E := generate f seed p
  isSimple E && E.all fun e => e.1 < f.numVertices && e.2 < f.numVertices

-- Without permutation, the edges are the family's own; with it, the degrees are the same.
#guard smallRuns.all fun (f, _, _, seed, _) =>
  canon (generate f seed false) == canon (f.edges seed).toList &&
    degrees (generate f seed true) == degrees (f.edges seed).toList

-- Components, against the oracle.
#guard smallRuns.all fun (f, _, c, seed, p) =>
  c.all fun c => (naiveComponents (generate f seed p)).length == c

-- `numEdges` predicts the count without building the graph, including generalized grids
-- with `d ≥ w` (truncated sums) and degenerate sizes.
#guard smallRuns.all fun (f, _, _, seed, p) => (generate f seed p).length == f.numEdges
#guard [(1, 1, 1), (2, 3, 1), (3, 2, 4), (5, 5, 2), (7, 4, 3), (4, 9, 5), (0, 3, 1)].all
  fun (w, h, d) => (ggridEdges w h d 0).size == ggridNumEdges w h d

-- Reproducible, and seed-dependent where randomness is used.
#guard generate (.gnm 50 250) 4 == generate (.gnm 50 250) 4
#guard canon (generate (.gnm 50 250) 0 false) != canon (generate (.gnm 50 250) 1 false)
#guard generate (.grid 5 7) 0 false != generate (.grid 5 7) 1 false
#guard canon (generate (.grid 5 7) 0 true) != canon (generate (.grid 5 7) 0 false)

-- The shuffle reorders: the grid's edges do not come out in generation order.
#guard generate (.grid 5 7) 0 false != (gridEdges 5 7).toList

-- Grid layout: vertex `(x, y)` is `y * w + x`.
#guard gridEdges 3 2 == #[(0, 1), (0, 3), (1, 2), (1, 4), (2, 5), (3, 4), (4, 5)]
#guard pathEdges 4 == #[(0, 1), (1, 2), (2, 3)]
#guard pathEdges 0 == #[]

-- G(n, m) at full density still finds every edge (K₅); a request above it gives up.
#guard canon (gnmEdges 0 5 10).toList ==
  ((List.range 5).flatMap fun u => ((List.range 5).filter (u < ·)).map fun v => (u, v))
#guard (gnmEdges 0 3 5).size == 3

-- `randomPerm` is a permutation, and not the identity; `shuffleArray` permutes.
#guard (List.range 5).all fun seed => [0, 1, 2, 17, 100].all fun n =>
  (randomPerm seed n).toList.mergeSort (· ≤ ·) == List.range n
#guard randomPerm 0 20 != Array.range 20
#guard (shuffleArray 3 #[5, 1, 5, 2, 9]).toList.mergeSort (· ≤ ·) == [1, 2, 5, 5, 9]

-- Larger instances (≤ 5000 edges): the generators are loops, so this exercises no deep
-- recursion.
#guard (generate (.grid 50 50) 0).length == 4900
#guard (generate (.gnm 1000 2000) 0).length == 2000
#guard (generate (.path 3000) 0).length == 2999
#guard (generate (.cubes 4 20 20 1) 0).length == 4 * ggridCount 20 20 1
