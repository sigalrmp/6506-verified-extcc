module

import ExtCC.Proofs.StarForest
meta import ExtCC.Proofs.StarForest
import ExtCCTest.Forest
meta import ExtCCTest.Forest

/-!
# Tests: star forests

`IsStarForest` agrees with the executable `isStarForest` used by the other tests, on every
list of at most three arcs over the vertices {0, 1, 2}; on the star forests among them,
the witness of (a) ⇒ (b) rebuilds the list exactly. `decide` works on small instances.
Axioms pinned (`propext`, `Quot.sound`) for every theorem.
-/

open ExtCC

/-- Every list of at most three arcs over the vertices {0, 1, 2} (820 lists). -/
def smallArcLists : List (List (Nat × Nat)) :=
  let arcs := (List.range 3).flatMap fun p => (List.range 3).map fun c => (p, c)
  let ext (Fs : List (List (Nat × Nat))) := Fs.flatMap fun F => arcs.map (· :: F)
  let l1 := ext [[]]
  let l2 := ext l1
  [] :: l1 ++ l2 ++ ext l2

#guard smallArcLists.length = 820

-- The `Prop` definition agrees with the executable check.
#guard smallArcLists.all fun F => decide (IsStarForest F) == isStarForest F

-- Both outcomes occur, so the agreement check is not vacuous. 13 star forests: the empty
-- list, 6 single arcs (p ≠ c), 6 two-arc stars (two children, the third vertex as parent);
-- three arcs would make every vertex a child.
#guard (smallArcLists.filter fun F => decide (IsStarForest F)).length = 13

-- The witness of (a) ⇒ (b): on a star forest, the arcs `(parentOr F v, v)` for its
-- children `v` are exactly `F`.
#guard (smallArcLists.filter fun F => decide (IsStarForest F)).all fun F =>
  (F.map Prod.snd).filterMap (fun v => rootArc (v, parentOr F v)) == F

-- `parentOr F` never returns a child, on every star forest above and every vertex.
#guard (smallArcLists.filter fun F => decide (IsStarForest F)).all fun F =>
  (List.range 4).all fun x => !(F.map Prod.snd).contains (parentOr F x)

-- Without the star-forest hypothesis it can: depth 2.
#guard parentOr [(1, 2), (2, 3)] 3 = 2

-- `decide` works.
example : IsStarForest [(1, 2), (1, 3), (5, 6)] := by decide
example : ¬ IsStarForest [(1, 2), (2, 3)] := by decide
example : ¬ IsStarForest [(1, 3), (2, 3)] := by decide
example : ¬ IsStarForest [(4, 4)] := by decide

-- The equivalence applies to a concrete forest.
example : ∃ r V, IsStarForestOf r V [(1, 2), (1, 3)] :=
  (isStarForest_iff_exists _).mp (by decide)

/-- info: 'ExtCC.isStarForest_iff_exists' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms isStarForest_iff_exists

/-- info: 'ExtCC.IsStarForest.perm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms IsStarForest.perm

/-- info: 'ExtCC.IsStarForest.parentOr_not_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms IsStarForest.parentOr_not_mem

/-- info: 'ExtCC.IsStarForest.parentOr_parentOr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms IsStarForest.parentOr_parentOr

/-- info: 'ExtCC.parentOr_eq_or_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms parentOr_eq_or_mem

/-- info: 'ExtCC.IsStarForest.parentOr_perm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms IsStarForest.parentOr_perm
