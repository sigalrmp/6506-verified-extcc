module

import ExtCC.Proofs.CC
meta import ExtCC.Proofs.CC
import ExtCCTest.ListInstance
meta import ExtCCTest.ListInstance
import ExtCCTest.Oracle
meta import ExtCCTest.Oracle
import ExtCC.Stream
import Workload
meta import Workload

/-!
# Tests: `cc` computes the connected components

Axioms pinned for `cc_inv`, `cc_correct`, `cc_components` and the lemmas behind them;
`cc_correct`, `cc_components` and the two directions specialize to the list instance and to
the proof model.

Checked by running `cc` on `randomGraphSuite 30` (90 graphs) with M = 1, 2, 3, 8 on the
list instance, with r = `parentOr` of the output: r u = r v exactly when the naive oracle
(`naiveComponents`, which shares no code with the algorithm) puts u and v in the same
component, over all pairs of endpoints and a few non-endpoints; and the two invariants
(S) (every vertex is in its root's component) and (C) (equal roots across every edge).
-/

open ExtCC

/-! ## Axioms -/

/-- info: 'ExtCC.cc_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cc_inv

/-- info: 'ExtCC.cc_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cc_correct

/-- info: 'ExtCC.cc_components' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cc_components

/-- info: 'ExtCC.cc_edge_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cc_edge_root

/-- info: 'ExtCC.cc_reach_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cc_reach_root

/--
info: 'ExtCC.cc_root_eq_of_reach' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cc_root_eq_of_reach

/--
info: 'ExtCC.cc_reach_of_root_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cc_reach_of_root_eq

/-- info: 'ExtCC.parentOr_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms parentOr_step

/--
info: 'ExtCC.parentOr_step_stream' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms parentOr_step_stream

/-- info: 'ExtCC.edge_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms edge_step

/-- info: 'ExtCC.reach_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms reach_step

/-! ## Specializations -/

-- `cc_correct` specializes to the list test instance ...
example (M : Nat) [NeZero M] (E : List (Nat × Nat)) :
    IsStarForest (Id.run (cc (S := TestStream M) ⟨E⟩)).1.toList ∧
      endpoints (Id.run (cc (S := TestStream M) ⟨E⟩)).1.toList ⊆ endpoints E ∧
      ∀ u v, parentOr (Id.run (cc (S := TestStream M) ⟨E⟩)).1.toList u =
        parentOr (Id.run (cc (S := TestStream M) ⟨E⟩)).1.toList v ↔ Reach E u v :=
  cc_correct (S := TestStream M) ⟨E⟩

-- ... and to the proof model, on any machine and costs.
example (P : Machine) (C : Costs) (E : ModelStream P C (Nat × Nat)) :
    IsStarForest (cc E).ret.1.contents ∧
      endpoints (cc E).ret.1.contents ⊆ endpoints E.contents ∧
      ∀ u v, parentOr (cc E).ret.1.contents u = parentOr (cc E).ret.1.contents v ↔
        Reach E.contents u v :=
  cc_correct E

-- `cc_components` specializes to the list test instance ...
example (M : Nat) [NeZero M] (E : List (Nat × Nat)) (u v : Nat) :
    parentOr (Id.run (cc (S := TestStream M) ⟨E⟩)).1.toList u =
        parentOr (Id.run (cc (S := TestStream M) ⟨E⟩)).1.toList v ↔ Reach E u v :=
  cc_components (S := TestStream M) ⟨E⟩ u v

-- ... and to the proof model, on any machine and costs; so do the two directions.
example (P : Machine) (C : Costs) (E : ModelStream P C (Nat × Nat)) (u v : Nat) :
    parentOr (cc E).ret.1.contents u = parentOr (cc E).ret.1.contents v ↔
      Reach E.contents u v :=
  cc_components E u v

example (P : Machine) (C : Costs) (E : ModelStream P C (Nat × Nat)) (u v : Nat)
    (h : Reach E.contents u v) :
    parentOr (cc E).ret.1.contents u = parentOr (cc E).ret.1.contents v :=
  cc_root_eq_of_reach E h

example (P : Machine) (C : Costs) (E : ModelStream P C (Nat × Nat)) (u v : Nat)
    (h : parentOr (cc E).ret.1.contents u = parentOr (cc E).ret.1.contents v) :
    Reach E.contents u v :=
  cc_reach_of_root_eq E h

-- A small instance: in the path 1 – 2 – 3 given as (2, 1), (2, 3), 1 and 3 get the same
-- root (with M = 1, so the recursion runs).
example : parentOr (Id.run (cc (S := TestStream 1) ⟨[(2, 1), (2, 3)]⟩)).1.toList 1 =
    parentOr (Id.run (cc (S := TestStream 1) ⟨[(2, 1), (2, 3)]⟩)).1.toList 3 :=
  (cc_components (S := TestStream 1) ⟨[(2, 1), (2, 3)]⟩ 1 3).mpr
    (show Reach [(2, 1), (2, 3)] 1 3 from
      (reach_of_mem (e := (2, 1)) (by simp)).2.trans (reach_of_mem (e := (2, 3)) (by simp)).1)

/-! ## By running, against the oracle -/

/-- `cc E` on the list instance with memory size `M`. -/
def runCC (M : Nat) [NeZero M] (E : List (Nat × Nat)) : List (Nat × Nat) :=
  (Id.run (cc (S := TestStream M) ⟨E⟩)).1.toList

/-- The oracle's reachability: u = v, or u and v are in one component of `naiveComponents`. -/
def oracleReach (comps : List (List Nat)) (u v : Nat) : Bool :=
  u == v || comps.any fun c => c.contains u && c.contains v

/-- Vertices to test: the endpoints of E, and three vertices that are not endpoints. -/
def testVertices (E : List (Nat × Nat)) : List Nat :=
  let V := endpointsOf E
  let big := V.foldl max 0 + 1
  V ++ [big, big + 1, big + 7]

/-- `cc_components`, decided on one run: same root ↔ oracle reachability, for all pairs of
`testVertices`. -/
def componentsHold (M : Nat) [NeZero M] (E : List (Nat × Nat)) : Bool :=
  let F := runCC M E
  let comps := naiveComponents E
  let W := testVertices E
  W.all fun u => W.all fun v => (parentOr F u == parentOr F v) == oracleReach comps u v

/-- The invariants, decided on one run: (S) every test vertex is oracle-connected to its
root, and (C) the ends of every edge have the same root. -/
def invariantsHold (M : Nat) [NeZero M] (E : List (Nat × Nat)) : Bool :=
  let F := runCC M E
  let comps := naiveComponents E
  (testVertices E).all (fun x => oracleReach comps x (parentOr F x)) &&
    E.all fun e => parentOr F e.1 == parentOr F e.2

#guard (randomGraphSuite 30).length = 90
#guard (randomGraphSuite 30).all (componentsHold 1)
#guard (randomGraphSuite 30).all (componentsHold 2)
#guard (randomGraphSuite 30).all (componentsHold 3)
#guard (randomGraphSuite 30).all (componentsHold 8)
#guard (randomGraphSuite 30).all (invariantsHold 1)
#guard (randomGraphSuite 30).all (invariantsHold 8)

-- Not vacuous: many test graphs have several components, and some recurse with M = 8.
#guard ((randomGraphSuite 30).filter fun E => (naiveComponents E).length ≥ 2).length ≥ 30
#guard (randomGraphSuite 30).any fun E => E.length > 8

-- The check catches a wrong root function: the identity (the empty forest) fails on a
-- graph with an edge between distinct vertices.
#guard !((testVertices [(1, 2)]).all fun u => (testVertices [(1, 2)]).all fun v =>
  (parentOr [] u == parentOr [] v) == oracleReach (naiveComponents [(1, 2)]) u v)
