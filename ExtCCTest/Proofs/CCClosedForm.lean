module

import ExtCC.Proofs.CCClosedForm
meta import ExtCC.Proofs.CCClosedForm

/-!
# Tests: the recurrence for `cc`'s I/O bound, unrolled

Each theorem uses only Lean's standard axioms. Numeric checks on five machines (B = 1, 2,
3; k = 2, 3; c = 2, 3): the unrolled forms against `ccBound`, the bookkeeping steps, the
closed form, and how far below the proved constant the actual ratio is.
-/

open ExtCC

/-! ## Axioms -/

/-- info: 'ExtCC.ceilDiv_two_pow_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ceilDiv_two_pow_succ

/-- info: 'ExtCC.ccBound_le_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ccBound_le_step

/-- info: 'ExtCC.ccBound_le_unroll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ccBound_le_unroll

/-- info: 'ExtCC.ceilDiv_two_pow_clog_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ceilDiv_two_pow_clog_le

/-- info: 'ExtCC.ccBound_le_levels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ccBound_le_levels

/-- info: 'ExtCC.lt_ceilDiv_two_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lt_ceilDiv_two_pow

/-- info: 'ExtCC.ccBound_eq_unroll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ccBound_eq_unroll

/-- info: 'ExtCC.ccBound_eq_levels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ccBound_eq_levels

/-- info: 'ExtCC.two_mul_scan_le_sort' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms two_mul_scan_le_sort

/-- info: 'ExtCC.stepCost_le_sort' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms stepCost_le_sort

/-- info: 'ExtCC.logFactor_two_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms logFactor_two_mul_le

/-- info: 'ExtCC.pow_mul_scan_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pow_mul_scan_le

/-- info: 'ExtCC.level_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms level_le

/-- info: 'ExtCC.two_pow_clog_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms two_pow_clog_le

/-- info: 'ExtCC.leaves_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms leaves_le

/-- info: 'ExtCC.ccBound_le_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ccBound_le_affine

/-- info: 'ExtCC.time_cc_le_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms time_cc_le_affine

/-- info: 'ExtCC.ccBound_le_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ccBound_le_closed

/-- info: 'ExtCC.time_cc_le_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms time_cc_le_closed

/-! ## Machines -/

/-- M = 3, B = 1, k = 2, c = 2 (the smallest machine allowed). -/
def tinyM : Machine :=
  { M := 3, B := 1, k := 2, c := 2,
    B_pos := by decide, two_le_k := by decide, two_le_c := by decide,
    B_dvd_M := by decide, merge_fits := by decide }

/-- M = 6, B = 2, k = 2, c = 2. -/
def m6 : Machine :=
  { M := 6, B := 2, k := 2, c := 2,
    B_pos := by decide, two_le_k := by decide, two_le_c := by decide,
    B_dvd_M := by decide, merge_fits := by decide }

/-- M = 9, B = 3, k = 2, c = 2. -/
def m9 : Machine :=
  { M := 9, B := 3, k := 2, c := 2,
    B_pos := by decide, two_le_k := by decide, two_le_c := by decide,
    B_dvd_M := by decide, merge_fits := by decide }

/-- M = 8, B = 2, k = 3, c = 2. -/
def m8k3 : Machine :=
  { M := 8, B := 2, k := 3, c := 2,
    B_pos := by decide, two_le_k := by decide, two_le_c := by decide,
    B_dvd_M := by decide, merge_fits := by decide }

/-- M = 4, B = 1, k = 3, c = 3. -/
def m4c3 : Machine :=
  { M := 4, B := 1, k := 3, c := 3,
    B_pos := by decide, two_le_k := by decide, two_le_c := by decide,
    B_dvd_M := by decide, merge_fits := by decide }

/-- The five test machines. -/
def machines : List Machine := [tinyM, m6, m9, m8k3, m4c3]

/-! ## The unrolled forms, as functions -/

/-- The right-hand side of `ccBound_le_unroll`. -/
def unrolled (P : Machine) (n i : Nat) : Nat :=
  (∑ j ∈ Finset.range i, 2 ^ j * stepCost P (n ⌈/⌉ 2 ^ j)) + 2 ^ i * ccBound P (n ⌈/⌉ 2 ^ i)

/-- The right-hand side of `ccBound_le_levels`. -/
def levels (P : Machine) (n : Nat) : Nat :=
  let d := Nat.clog 2 (n ⌈/⌉ P.M)
  (∑ j ∈ Finset.range d, 2 ^ j * stepCost P (n ⌈/⌉ 2 ^ j)) +
    2 ^ d * baseCost P (n ⌈/⌉ 2 ^ d)

/-! ## Checks -/

-- `ccBound_le_unroll` for i ≤ 6 and n < 100 (for i beyond the recursion depth, a
-- `baseCost` leaf is replaced by `stepCost`, so the right side grows).
#guard machines.all fun P => (List.range 100).all fun n =>
  (List.range 7).all fun i => ccBound P n ≤ unrolled P n i

-- `ccBound_le_levels` for n < 300.
#guard machines.all fun P => (List.range 300).all fun n => ccBound P n ≤ levels P n

-- `ccBound_eq_levels` for n < 300.
#guard machines.all fun P => (List.range 300).all fun n => ccBound P n == levels P n

-- Pinned values (n = 100 on each machine).
#guard machines.map (ccBound · 100) == [38636, 14900, 7303, 9652, 33252]

/-! ## Closed form -/

example (P : Machine) (E : ModelStream P (exactCosts P) (Nat × Nat)) :
    (cc E).time ≤
      (200 + 64 * Nat.clog 2 (ExtMem.length E ⌈/⌉ P.M)) * P.sort (ExtMem.length E) :=
  time_cc_le_affine (exactCosts_within P) E

example (P : Machine) (E : ModelStream P (exactCosts P) (Nat × Nat)) :
    (cc E).time ≤
      200 * P.sort (ExtMem.length E) * (1 + Nat.clog 2 (ExtMem.length E ⌈/⌉ P.M)) :=
  time_cc_le_closed (exactCosts_within P) E

/-- sort(n)·(1 + ⌈log₂ ⌈n/M⌉⌉), the closed form without its constant. -/
def sortLog (P : Machine) (n : Nat) : Nat := P.sort n * (1 + Nat.clog 2 (n ⌈/⌉ P.M))

/-- (200 + 64·⌈log₂ ⌈n/M⌉⌉)·sort(n), the right-hand side of `ccBound_le_affine`. -/
def affine (P : Machine) (n : Nat) : Nat := (200 + 64 * Nat.clog 2 (n ⌈/⌉ P.M)) * P.sort n

-- `ccBound_le_affine` for n < 300, and it is never weaker than `ccBound_le_closed`.
#guard machines.all fun P => (List.range 300).all fun n => ccBound P n ≤ affine P n
#guard machines.all fun P => (List.range 300).all fun n => affine P n ≤ 200 * sortLog P n

-- `ccBound_le_closed` for n < 300.
#guard machines.all fun P => (List.range 300).all fun n => ccBound P n ≤ 200 * sortLog P n

-- The bookkeeping steps, on numbers.
#guard machines.all fun P => (List.range 100).all fun s => stepCost P s ≤ 16 * P.sort (2 * s)
#guard machines.all fun P => (List.range 100).all fun n =>
  logFactor P (2 * n) ≤ 2 * logFactor P n
#guard machines.all fun P => (List.range 100).all fun n => (List.range 8).all fun j =>
  2 ^ j * P.scan (2 * (n ⌈/⌉ 2 ^ j)) ≤ 2 * P.scan n + 3 * 2 ^ j

/-- The largest ratio ccBound(n) / (sort(n)·(1 + d)) over 1 ≤ n < N, in thousandths. -/
def maxRatio (P : Machine) (N : Nat) : Nat :=
  ((List.range N).drop 1).foldl (fun m n => max m (ccBound P n * 1000 / sortLog P n)) 0

-- Pinned: the largest ratio over 1 ≤ n < 300 is below 7 on every machine, against the
-- proved constant 200.
#guard machines.map (maxRatio · 300) == [5129, 4960, 5150, 6768, 5845]

