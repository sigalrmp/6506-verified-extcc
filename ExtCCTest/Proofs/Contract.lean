module

import ExtCC.Proofs.Contract
import ExtCCTest.ListInstance

/-!
# Tests: the contraction correctness theorem

`contract_perm` uses only Lean's three standard axioms (no `sorryAx`), and it applies to
the lawful list instance.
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
