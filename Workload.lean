module

import Std.Data.HashSet

/-!
# Workloads: reproducible pseudo-random inputs

Inputs for tests, timing scripts and benchmarks, kept out of the algorithm library and the
test library so both can use them. All randomness comes from one linear congruential
generator (`lcg`).

* `randomGraph` (edge lists, with loops and parallel edges allowed), `randomGraphSuite`
  (a fixed family of small random graphs) and `randomRecords` (records to sort).
* Benchmark graph families (`Family`), after the classes of Brodal et al. (SEA 2021):
  G(n, m), the 4-neighbour grid, cubes (disjoint layers of generalized grids) and the
  path. `generate` builds one: node IDs optionally permuted at random, edges in a
  pseudo-random order. All are simple graphs (no loops, no repeated edges). Generators
  are loops over arrays, so the stack does not grow with the graph.
-/

public section

/-- One step of a 64-bit linear congruential generator. -/
def lcg (s : Nat) : Nat :=
  (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

/-- `m` pseudo-random edges on vertices `{0, …, n-1}`, scaled by `scale` and shifted by
`offset` (so vertex labels need not be small or contiguous), from seed `seed`.
Tail-recursive (edges are collected in reverse, then reversed), so the stack does not
grow with `m`. -/
def randomGraph (seed n m : Nat) (scale : Nat := 1) (offset : Nat := 0) :
    List (Nat × Nat) :=
  let rec go (s : Nat) (acc : List (Nat × Nat)) : Nat → List (Nat × Nat)
    | 0 => acc.reverse
    | k + 1 =>
      let s₁ := lcg s
      let s₂ := lcg s₁
      go s₂ (((s₁ / 2 ^ 33) % n * scale + offset, (s₂ / 2 ^ 33) % n * scale + offset) :: acc) k
  go (lcg (seed + 1)) [] m

/-- Small random graphs: for each seed below `seeds`, one graph on 5, one on 12 and one on
40 vertices, with up to 8, 29 and 40 edges. -/
def randomGraphSuite (seeds : Nat) : List (List (Nat × Nat)) :=
  (List.range seeds).flatMap fun seed =>
    [randomGraph seed 5 (seed % 9), randomGraph seed 12 (seed % 25 + 5),
      randomGraph seed 40 (seed % 33 + 8)]

/-- `n` records `(key, i)` with pseudo-random keys below `range`, from seed `seed`. -/
def randomRecords (seed n range : Nat) : List (Nat × Nat) := Id.run do
  let mut s := lcg (seed + 1)
  let mut out := Array.mkEmpty n
  for i in [0:n] do
    out := out.push ((s / 2 ^ 33) % range, i)
    s := lcg s
  pure out.toList

/-! ## Benchmark graph families -/

/-- A pseudo-random index in `[0, i]` from the LCG state `s` (slightly biased when `i + 1`
does not divide 2³¹). -/
def lcgIndex (s i : Nat) : Nat :=
  (s / 2 ^ 33) % (i + 1)

/-- Fisher–Yates shuffle of `a`, from seed `seed`. -/
def shuffleArray {α : Type} (seed : Nat) (a : Array α) : Array α := Id.run do
  let mut a := a
  let mut s := lcg (seed + 1)
  for t in [1:a.size] do
    let i := a.size - t
    a := a.swapIfInBounds i (lcgIndex s i)
    s := lcg s
  pure a

/-- A pseudo-random permutation of `{0, …, n-1}`, as the array of images. -/
def randomPerm (seed n : Nat) : Array Nat :=
  shuffleArray seed (Array.range n)

/-- Put a generated edge array on vertices `{0, …, n-1}` into its final form: if
`permute`, relabel every vertex by `randomPerm`; then shuffle the edges. -/
def arrange (seed : Nat) (permute : Bool) (n : Nat) (E : Array (Nat × Nat)) :
    List (Nat × Nat) :=
  let π := randomPerm (2 * seed + 1) n
  let E := if permute then E.map fun e => (π[e.1]?.getD e.1, π[e.2]?.getD e.2) else E
  (shuffleArray (2 * seed + 2) E).toList

/-- G(n, m): `m` distinct edges, no loops, chosen uniformly at random by rejection.
Needs `n ≥ 2` and `m` well below n(n-1)/2; gives up after `8m + 64` draws, so on
a too-dense request it can return fewer than `m` edges. -/
def gnmEdges (seed n m : Nat) : Array (Nat × Nat) := Id.run do
  let mut seen : Std.HashSet (Nat × Nat) := {}
  let mut out : Array (Nat × Nat) := Array.mkEmpty m
  let mut s := lcg (seed + 1)
  for _ in [0:8 * m + 64] do
    if out.size ≥ m then break
    let s₁ := lcg s
    let s₂ := lcg s₁
    s := s₂
    let u := (s₁ / 2 ^ 33) % n
    let v := (s₂ / 2 ^ 33) % n
    if u != v && !seen.contains (min u v, max u v) then
      seen := seen.insert (min u v, max u v)
      out := out.push (u, v)
  pure out

/-- The `w × h` grid with 4-neighbour edges; vertex `(x, y)` is `y * w + x`. -/
def gridEdges (w h : Nat) : Array (Nat × Nat) := Id.run do
  let mut out : Array (Nat × Nat) := #[]
  for y in [0:h] do
    for x in [0:w] do
      let v := y * w + x
      if x + 1 < w then out := out.push (v, v + 1)
      if y + 1 < h then out := out.push (v, v + w)
  pure out

/-- The `w × h` generalized grid of distance `d`: an edge between every two vertices at
∞-norm distance at most `d` (internal degree 4d(d+1)); vertex `(x, y)` is
`base + y * w + x`. Each edge once, towards the later vertex. -/
def ggridEdges (w h d base : Nat) : Array (Nat × Nat) := Id.run do
  let mut out : Array (Nat × Nat) := #[]
  for y in [0:h] do
    for x in [0:w] do
      for y' in [y:min h (y + d + 1)] do
        for x' in [x - d:min w (x + d + 1)] do
          if y' > y || x' > x then
            out := out.push (base + y * w + x, base + y' * w + x')
  pure out

/-- `layers` disjoint copies of the `w × h` generalized grid of distance `d` (Brodal et
al.'s "cubes"): one component per layer. -/
def cubesEdges (layers w h d : Nat) : Array (Nat × Nat) :=
  (Array.range layers).foldl (fun acc l => acc ++ ggridEdges w h d (l * w * h)) #[]

/-- The path `0 – 1 – … – (n-1)`. -/
def pathEdges (n : Nat) : Array (Nat × Nat) :=
  (Array.range (n - 1)).map fun i => (i, i + 1)

/-- A benchmark graph family with its parameters. -/
inductive Family where
  /-- G(n, m): `m` uniformly random distinct edges on `n` vertices. -/
  | gnm (n m : Nat)
  /-- The `w × h` grid, 4-neighbour edges. -/
  | grid (w h : Nat)
  /-- `layers` disjoint `w × h` generalized grids of distance `d`. -/
  | cubes (layers w h d : Nat)
  /-- The path on `n` vertices. -/
  | path (n : Nat)
  deriving Repr, BEq, DecidableEq

/-- The number of vertices (before any permutation, vertices are `0, …, n-1`). -/
def Family.numVertices : Family → Nat
  | .gnm n _ => n
  | .grid w h => w * h
  | .cubes layers w h _ => layers * w * h
  | .path n => n

/-- The edge count of the `w × h` generalized grid of distance `d`, without building it:
the ordered pairs at offsets (dx, dy) with |dx|, |dy| ≤ d number
(Σ_dx (w − |dx|))·(Σ_dy (h − |dy|)) (truncated at 0), minus the `w·h` at offset (0, 0),
halved. -/
def ggridNumEdges (w h d : Nat) : Nat :=
  let sx := w + 2 * ((List.range d).map fun i => w - (i + 1)).sum
  let sy := h + 2 * ((List.range d).map fun i => h - (i + 1)).sum
  (sx * sy - w * h) / 2

/-- The number of edges `generate` returns, without building the graph (for G(n, m), the
requested `m`, which `gnmEdges` reaches unless `m` is close to n(n-1)/2). -/
def Family.numEdges : Family → Nat
  | .gnm _ m => m
  | .grid w h => (w - 1) * h + w * (h - 1)
  | .cubes layers w h d => layers * ggridNumEdges w h d
  | .path n => n - 1

/-- The edges, on vertices `0, …, n-1`, before permutation and shuffling. -/
def Family.edges (seed : Nat) : Family → Array (Nat × Nat)
  | .gnm n m => gnmEdges seed n m
  | .grid w h => gridEdges w h
  | .cubes layers w h d => cubesEdges layers w h d
  | .path n => pathEdges n

/-- The family's name, as a CSV field. -/
def Family.name : Family → String
  | .gnm .. => "gnm"
  | .grid .. => "grid"
  | .cubes .. => "cubes"
  | .path _ => "path"

/-- The family's parameters, as a CSV field (`;`-separated). -/
def Family.params : Family → String
  | .gnm n m => s!"n={n};m={m}"
  | .grid w h => s!"w={w};h={h}"
  | .cubes layers w h d => s!"layers={layers};w={w};h={h};d={d}"
  | .path n => s!"n={n}"

/-- A graph of family `f` from seed `seed`: node IDs permuted at random if `permute`,
edges shuffled. -/
def generate (f : Family) (seed : Nat) (permute : Bool := true) : List (Nat × Nat) :=
  arrange seed permute f.numVertices (f.edges seed)

end
