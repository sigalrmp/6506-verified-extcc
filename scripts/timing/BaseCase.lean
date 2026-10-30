import ExtCC.BaseCase

/-!
# Timing check: the base case updates its hash map in place

Run with `lake env lean scripts/timing/BaseCase.lean` (after `lake build`). Not part of
`lake test`: a slow run still passes, so this is a check to read, not a test that fails.

`relaxEdge` must update the label map in place. If an `insert` ran while the old map was
still referenced, Lean would copy the whole bucket array: O(|V|) per edge, O(|V|·|E|) per
pass.

* **Favourable order** (a path listed from its minimum outwards) converges in one pass
  plus one to confirm, so total work should be linear: doubling n should about double
  the time. Quadrupling would mean the map is being copied on every edge.
* **Worst-case order** (the same path listed from the far end) needs about n passes of
  n edges each, so doubling n should about quadruple the time. That is the algorithm,
  not copying.
* **Control:** `relaxEdgeCopying` is `relaxEdge` with one change, reading the old map
  after the inserts, which forces a copy per edge. On the favourable path it should scale
  clearly worse than linear, showing that this check can tell the two apart.

Times are from Lean's interpreter (slower than compiled code, but it follows the same
in-place/copy rules, so the scaling is meaningful).
-/

open ExtCC

/-- Time `baseForest` on the edge list `E` and print the result. -/
def timeBase (name : String) (E : List (Nat × Nat)) : IO Unit := do
  let t0 ← IO.monoMsNow
  let F := baseForest E
  -- Force the result before reading the clock.
  let arcs := F.length
  IO.println s!"{name}, |E| = {E.length}: {arcs} arcs, {(← IO.monoMsNow) - t0} ms"

/-- Path 1 - 2 - ... - (n+1), listed from vertex 1 outwards. -/
def favourablePath (n : Nat) : List (Nat × Nat) := (List.range n).map fun i => (i + 1, i + 2)

/-- The same path, listed from the far end, so the minimum moves one hop per pass. -/
def worstPath (n : Nat) : List (Nat × Nat) := (List.range n).reverse.map fun i => (i + 2, i + 1)

/-- Control: `relaxEdge`, but the flag also reads the old map after the inserts, so the
map is still referenced when they run and each insert copies it. -/
def relaxEdgeCopying : Std.HashMap Nat Nat × Bool → Nat × Nat → Std.HashMap Nat Nat × Bool
  | (lab, changed), e =>
    let a := label lab e.1
    let b := label lab e.2
    let m := min a b
    let lab' := (lab.insert e.1 m).insert e.2 m
    (lab', changed || decide (m < a) || decide (m < b) || decide (lab.size + 1 = 0))

/-- `fixLabels` with the copying step (no termination proof needed for a script). -/
partial def fixLabelsCopying (E : List (Nat × Nat)) (lab : Std.HashMap Nat Nat) :
    Std.HashMap Nat Nat :=
  let r := E.foldl relaxEdgeCopying (lab, false)
  if r.2 then fixLabelsCopying E r.1 else lab

/-- Time the copying control on `E`. -/
def timeCopying (E : List (Nat × Nat)) : IO Unit := do
  let t0 ← IO.monoMsNow
  let size := (fixLabelsCopying E ∅).size
  IO.println s!"control (copying), |E| = {E.length}: {size} labels, {(← IO.monoMsNow) - t0} ms"

#eval do
  for n in [2000, 4000, 8000, 16000] do timeBase "favourable" (favourablePath n)
  for n in [2000, 4000, 8000, 16000] do timeCopying (favourablePath n)
  for n in [250, 500, 1000] do timeBase "worst-case" (worstPath n)
