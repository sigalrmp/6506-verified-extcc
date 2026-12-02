module

import ExtCC.Proofs.NoStarLeaf
meta import ExtCC.Proofs.NoStarLeaf
import ExtCCTest.SmallCases
meta import ExtCCTest.SmallCases
import ExtCC.Stream

/-!
# Tests: no star leaf survives contraction

Axioms pinned for both theorems; each specializes to the list instance and to the proof
model. On the list instance, checked exhaustively on small inputs: no leaf of a star
forest is a vertex of `contract F E`, and every vertex of it is a relabeled vertex of E.
Without the star-forest hypothesis a leaf can survive (depth 2).
-/

open ExtCC

/-- info: 'ExtCC.mem_endpoints_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mem_endpoints_contract

/-- info: 'ExtCC.child_not_mem_endpoints_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms child_not_mem_endpoints_contract

-- Both theorems specialize to the list test instance.
example (F E : List (Nat × Nat)) (hF : IsStarForest F) (v : Nat) (hv : v ∈ F.map Prod.snd) :
    v ∉ endpoints (Id.run (contract (S := TestStream 1) ⟨F⟩ ⟨E⟩)).1.toList :=
  child_not_mem_endpoints_contract (S := TestStream 1) ⟨F⟩ ⟨E⟩ hF hv

example (F E : List (Nat × Nat)) (w : Nat)
    (hw : w ∈ endpoints (Id.run (contract (S := TestStream 1) ⟨F⟩ ⟨E⟩)).1.toList) :
    ∃ x ∈ endpoints E, w = parentOr F x :=
  mem_endpoints_contract (S := TestStream 1) ⟨F⟩ ⟨E⟩ hw

-- ... and to the proof model, on any machine and costs.
example (P : Machine) (C : Costs) (F E : ModelStream P C (Nat × Nat))
    (hF : IsStarForest F.contents) (v : Nat) (hv : v ∈ F.contents.map Prod.snd) :
    v ∉ endpoints (contract F E).ret.1.contents :=
  child_not_mem_endpoints_contract F E hF hv

example (P : Machine) (C : Costs) (F E : ModelStream P C (Nat × Nat)) (w : Nat)
    (hw : w ∈ endpoints (contract F E).ret.1.contents) :
    ∃ x ∈ endpoints E.contents, w = parentOr F.contents x :=
  mem_endpoints_contract F E hw

-- No star leaf survives, for every star forest and edge list above (61 × 273 pairs).
#guard starForests4.all fun F => arcLists4.all fun E =>
  (F.map Prod.snd).all fun v => !(endpoints (runContract F E)).contains v

-- Every vertex of `contract F E` is `parentOr F x` for an endpoint x of E, for every F
-- above (star forest or not).
#guard arcLists4.all fun F => arcLists4.all fun E =>
  (endpoints (runContract F E)).all fun w =>
    (endpoints E).any fun x => parentOr F x == w

-- Without the star-forest hypothesis a leaf survives: in the depth-2 tree 1 → 2 → 3,
-- the edge (3, 0) becomes (2, 0), and 2 is a child.
#guard runContract [(1, 2), (2, 3)] [(3, 0)] = [(2, 0)]
