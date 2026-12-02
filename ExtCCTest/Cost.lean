module

import ExtCC.Cost

/-!
# Tests: machine parameters and budgets

The constraints in `Machine` can be met, including by the smallest machine they allow;
scans, sorts and budgets have the expected values on a small machine; `WithinBudget`
holds for the budgets themselves and fails for a cost that exceeds them.
-/

open ExtCC

/-- A small machine: 2-record blocks, 3-way merges, 8 records of memory ((3 + 1)·2 ≤ 8),
c = 2. -/
def small : Machine :=
  { M := 8, B := 2, k := 3, c := 2,
    B_pos := by decide, two_le_k := by decide, two_le_c := by decide, B_dvd_M := by decide,
    merge_fits := by decide }

-- The smallest machine allowed: M = (k + 1)·B with k = 2, B = 1, and c = 2.
example : Machine :=
  { M := 3, B := 1, k := 2, c := 2,
    B_pos := by decide, two_le_k := by decide, two_le_c := by decide, B_dvd_M := by decide,
    merge_fits := by decide }

/-! ## Scan: ⌈n/B⌉ -/

example : small.scan 0 = 0 := by decide
example : small.scan 1 = 1 := by decide
example : small.scan 4 = 2 := by decide
example : small.scan 5 = 3 := by decide

/-! ## Sort: c · ⌈n/B⌉ · (1 + ⌈log_k ⌈n/M⌉⌉) -/

-- Fits in memory: one run, no merge passes: 2 · 4 · (1 + 0).
example : small.sort 8 = 8 := by decide
-- Two runs, one merge pass: 2 · 5 · (1 + 1).
example : small.sort 9 = 20 := by decide
-- Nine runs = 3², two merge passes: 2 · 36 · (1 + 2).
example : small.sort 72 = 216 := by decide
-- Ten runs > 3², three merge passes: 2 · 40 · (1 + 3).
example : small.sort 80 = 320 := by decide

/-! ## `WithinBudget` -/

example : WithinBudget small (budget small) := budget_within small

-- A load that costs one block more than its budget violates the hypothesis.
example : ¬ WithinBudget small { budget small with load := fun i => small.scan i + 1 } :=
  fun h => absurd (h.load 0) (by decide)
