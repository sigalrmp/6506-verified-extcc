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
forest is a vertex of G′, and every vertex of G′ is a relabeled vertex of E₂. Without the
star-forest hypothesis a leaf can survive (depth 2).
-/

open ExtCC

/-- info: 'ExtCC.mem_endpoints_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mem_endpoints_contract

/-- info: 'ExtCC.child_not_mem_endpoints_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms child_not_mem_endpoints_contract

-- Both theorems specialize to the list test instance.
example (F E₂ : List (Nat × Nat)) (hF : IsStarForest F) (v : Nat) (hv : v ∈ F.map Prod.snd) :
    v ∉ endpoints (Id.run (contract (S := TestStream 1) ⟨F⟩ ⟨E₂⟩)).1.toList :=
  child_not_mem_endpoints_contract (S := TestStream 1) ⟨F⟩ ⟨E₂⟩ hF hv

example (F E₂ : List (Nat × Nat)) (w : Nat)
    (hw : w ∈ endpoints (Id.run (contract (S := TestStream 1) ⟨F⟩ ⟨E₂⟩)).1.toList) :
    ∃ x ∈ endpoints E₂, w = parentOr F x :=
  mem_endpoints_contract (S := TestStream 1) ⟨F⟩ ⟨E₂⟩ hw

-- ... and to the proof model, on any machine and costs.
example (P : Machine) (C : Costs) (F E₂ : ModelStream P C (Nat × Nat))
    (hF : IsStarForest F.contents) (v : Nat) (hv : v ∈ F.contents.map Prod.snd) :
    v ∉ endpoints (contract F E₂).ret.1.contents :=
  child_not_mem_endpoints_contract F E₂ hF hv

example (P : Machine) (C : Costs) (F E₂ : ModelStream P C (Nat × Nat)) (w : Nat)
    (hw : w ∈ endpoints (contract F E₂).ret.1.contents) :
    ∃ x ∈ endpoints E₂.contents, w = parentOr F.contents x :=
  mem_endpoints_contract F E₂ hw

-- No star leaf survives, for every star forest and edge list above (61 × 273 pairs).
#guard starForests4.all fun F => arcLists4.all fun E₂ =>
  (F.map Prod.snd).all fun v => !(endpoints (runContract F E₂)).contains v

-- Every vertex of G′ is `parentOr F x` for an endpoint x of E₂, for every F above (star
-- forest or not).
#guard arcLists4.all fun F => arcLists4.all fun E₂ =>
  (endpoints (runContract F E₂)).all fun w =>
    (endpoints E₂).any fun x => parentOr F x == w

-- Without the star-forest hypothesis a leaf survives: in the depth-2 tree 1 → 2 → 3,
-- the edge (3, 0) becomes (2, 0), and 2 is a child.
#guard runContract [(1, 2), (2, 3)] [(3, 0)] = [(2, 0)]
