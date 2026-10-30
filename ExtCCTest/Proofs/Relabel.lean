module

import ExtCC.Proofs.Relabel
import ExtCCTest.ListInstance

/-!
# Tests: the relabeling correctness theorem

`relabel_perm` uses only Lean's three standard axioms (no `sorryAx`), and it applies to the
lawful list instance.
-/

open ExtCC

/-- info: 'ExtCC.relabel_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms relabel_perm

-- The theorem specializes to the list test instance.
example (F I : List (Nat × Nat)) :
    ((Id.run (relabel (S := TestStream 1) ⟨F⟩ ⟨I⟩)).1.toList).Perm
      (I.map fun e => (parentOr F e.1, parentOr F e.2)) :=
  relabel_perm (S := TestStream 1) ⟨F⟩ ⟨I⟩
