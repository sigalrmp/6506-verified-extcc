module

import ExtCC.Proofs.IO

/-!
# Tests: I/O bounds on the proof model

Each bound uses only Lean's standard axioms (no `sorryAx`) and applies with costs equal
to the budgets (`budget`), so its `WithinBudget` hypothesis can be met.
-/

open ExtCC

/-- info: 'ExtCC.time_relabel_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms time_relabel_le

-- With costs equal to the budgets.
example (P : Machine) (F I : ModelStream P (budget P) (Nat × Nat)) :
    (relabel F I).time ≤
      P.sort (ExtMem.length F) + 2 * P.sort (ExtMem.length I) +
        2 * (2 * P.scan (ExtMem.length I) + P.scan (ExtMem.length F)) :=
  time_relabel_le (budget_within P) F I

/-- info: 'ExtCC.time_contract_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms time_contract_le

-- With costs equal to the budgets.
example (P : Machine) (F E : ModelStream P (budget P) (Nat × Nat)) :
    (contract F E).time ≤
      P.sort (ExtMem.length F) + 2 * P.sort (ExtMem.length E) +
        2 * (2 * P.scan (ExtMem.length E) + P.scan (ExtMem.length F)) +
        2 * P.scan (ExtMem.length E) :=
  time_contract_le (budget_within P) F E
