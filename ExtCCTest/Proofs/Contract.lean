module

import ExtCC.Proofs.Contract
import ExtCCTest.ListInstance
import ExtCC.Stream

/-!
# Tests: the contraction correctness theorem

`contract_perm` uses only Lean's three standard axioms (no `sorryAx`), and it applies to
the lawful list instance and to the proof model.
-/

open ExtCC

/-- info: 'ExtCC.contract_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms contract_perm

-- The theorem specializes to the list test instance.
example (F E₂ : List (Nat × Nat)) :
    ((Id.run (contract (S := TestStream 1) ⟨F⟩ ⟨E₂⟩)).1.toList).Perm
      ((E₂.map fun e => (parentOr F e.1, parentOr F e.2)).filter fun e => e.1 != e.2) :=
  contract_perm (S := TestStream 1) ⟨F⟩ ⟨E₂⟩

-- The theorem specializes to the proof model, on any machine and costs.
example (P : Machine) (C : Costs) (F E₂ : ModelStream P C (Nat × Nat)) :
    (contract F E₂).ret.1.contents.Perm
      ((E₂.contents.map fun e => (parentOr F.contents e.1, parentOr F.contents e.2)).filter
        fun e => e.1 != e.2) :=
  contract_perm F E₂
