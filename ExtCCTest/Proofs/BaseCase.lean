module

import ExtCC.Proofs.BaseCase
meta import ExtCC.Proofs.BaseCase
import Workload
meta import Workload
import ExtCCTest.ListInstance
import ExtCC.Stream

/-!
# Tests: correctness of the base case

Axioms pinned for the main theorems. `contents_baseCase` specializes to the list instance
and the proof model; `baseForest_inv` is a statement about lists (no instance), so its two
parts are checked by running, on the same graphs as below. The facts they prove, checked
by running the code on `randomGraphSuite 30` plus hand-built graphs (a long path in
reverse order, which needs many passes): at the fixpoint the labels agree across every
edge, a further pass reports no change, and the final labels are idempotent. A mutation
check shows the idempotence check is not vacuous: after a single pass (no fixpoint),
labels need not be idempotent.
-/

open ExtCC

/-- The final labels as a function. -/
def finalLabel (E : List (Nat × Nat)) : Nat → Nat := label (fixLabels E ∅)

/-- The three facts, checked on `E` for every endpoint. -/
def baseFactsHold (E : List (Nat × Nat)) : Bool :=
  let r := finalLabel E
  E.all (fun e => r e.1 == r e.2) &&
  !(relaxAll E (fixLabels E ∅)).2 &&
  (endpoints E).all fun v => r (r v) == r v

/-- A path 0 – 1 – … – n with its edges listed from the far end. -/
def reversePath (n : Nat) : List (Nat × Nat) :=
  (List.range n).reverse.map fun i => (i + 1, i)

#guard (randomGraphSuite 30).all baseFactsHold
#guard baseFactsHold (reversePath 40)
#guard baseFactsHold [(5, 3), (3, 1), (8, 9), (9, 2), (7, 7)]
#guard baseFactsHold []

-- Not vacuous: one pass over `[(2, 3), (1, 2)]` gives 3 the label 2 but 2 the label 1,
-- so the single-pass labels are not idempotent at 3.
#guard
  let lab := (relaxAll [(2, 3), (1, 2)] ∅).1
  label lab 3 = 2 ∧ label lab (label lab 3) = 1

/-- info: 'ExtCC.label_fixLabels_idem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms label_fixLabels_idem

/-- info: 'ExtCC.reach_label_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reach_label_final

/-- info: 'ExtCC.label_eq_of_stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms label_eq_of_stable

-- `baseForest_inv`, checked by running: a star forest on the input's vertices.
#guard ((randomGraphSuite 30) ++ [reversePath 40, [(5, 3), (3, 1), (8, 9), (9, 2), (7, 7)]]).all
  fun E => decide (IsStarForest (baseForest E)) &&
    (endpoints (baseForest E)).all fun x => (endpoints E).contains x

/-- info: 'ExtCC.baseForest_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms baseForest_inv

/-- info: 'ExtCC.contents_baseCase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms contents_baseCase

-- `contents_baseCase` specializes to the list instance ...
example (E : List (Nat × Nat)) (h : E.length ≤ 5) :
    (Id.run (baseCase (S := TestStream 5) ⟨E⟩ h)).1.toList = baseForest E :=
  contents_baseCase (S := TestStream 5) ⟨E⟩ h

-- ... and to the proof model, on any machine and costs.
example (P : Machine) (C : Costs) (E : ModelStream P C (Nat × Nat))
    (h : ExtMem.length E ≤ ExtMem.memSize (ModelStream P C)) :
    (baseCase E h).ret.1.contents = baseForest E.contents :=
  contents_baseCase E h
