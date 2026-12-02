module

import ExtCC.Proofs.CCBound
meta import ExtCC.Proofs.CCBound

/-!
# Tests: `cc`'s I/O bound as a recurrence

Each theorem uses only Lean's standard axioms and applies with `budget`. Numeric
checks: the actual cost of `cc` on the proof model, with costs equal to the budgets, against
`baseCost` (|E| ≤ M) and against one level of the recurrence,
2·baseCost(⌈n/2⌉) + stepCost(n) (M < |E| ≤ 2M, so both recursive calls are base cases),
and against `ccBound` on graphs that recurse at least two levels.
-/

open ExtCC Cslib.Algorithms.Lean

/-! ## Axioms -/

/-- info: 'ExtCC.Machine.sort_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Machine.sort_mono

/-- info: 'ExtCC.baseCost_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms baseCost_mono

/-- info: 'ExtCC.stepCost_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms stepCost_mono

/-- info: 'ExtCC.baseCost_le_stepCost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms baseCost_le_stepCost

/-- info: 'ExtCC.time_baseCase_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms time_baseCase_le

/-- info: 'ExtCC.time_cc_base_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms time_cc_base_le

/-- info: 'ExtCC.time_cc_step_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms time_cc_step_le

/-! ## With costs equal to the budgets -/

example (P : Machine) (E : ModelStream P (budget P) (Nat × Nat))
    (h : ExtMem.length E ≤ P.M) : (cc E).time ≤ baseCost P (ExtMem.length E) :=
  time_cc_base_le (budget_within P) E h

example (P : Machine) (E : ModelStream P (budget P) (Nat × Nat))
    (h : P.M < ExtMem.length E) :
    ∃ E₁ G' : ModelStream P (budget P) (Nat × Nat),
      ExtMem.length E₁ = ExtMem.length E / 2 ∧
      ExtMem.length G' ≤ ExtMem.length E - ExtMem.length E / 2 ∧
      (cc E).time ≤ (cc E₁).time + (cc G').time + stepCost P (ExtMem.length E) :=
  time_cc_step_le (budget_within P) E h

-- A step costs at least a base case on the same size, for any machine.
example (P : Machine) (n : Nat) : baseCost P n ≤ stepCost P n := baseCost_le_stepCost P n

/-! ## Numbers on a tiny machine -/

/-- The smallest machine allowed: M = 3, B = 1, k = 2, c = 2. -/
def tinyM : Machine :=
  { M := 3, B := 1, k := 2, c := 2,
    B_pos := by decide, two_le_k := by decide, two_le_c := by decide,
    B_dvd_M := by decide, merge_fits := by decide }

/-- Streams on `tinyM`, each operation costing exactly its budget. -/
abbrev TinyMS := ModelStream tinyM (budget tinyM)

/-- The cost of `cc E` alone on `tinyM` (the initial `store` subtracted). -/
def ccTime (E : List (Nat × Nat)) : Nat :=
  let x : TimeM ℕ Unit := do
    let ⟨s, _⟩ ← ExtMem.store (S := TinyMS) E
    let _ ← cc s
    pure ()
  x.time - tinyM.scan E.length

/-- One level of the recurrence, for 3 < n ≤ 6 edges on `tinyM`: both recursive calls
are base cases on at most ⌈n/2⌉ edges. -/
def oneLevel (n : Nat) : Nat := 2 * baseCost tinyM (n - n / 2) + stepCost tinyM n

-- `baseCost_le_stepCost` on numbers: baseCost 6 = 6 + 12 = 18 ≤ stepCost 6 = 210.
#guard baseCost tinyM 6 == 18 && baseCost tinyM 6 ≤ stepCost tinyM 6

-- Base case.
#guard ccTime [(1, 2), (2, 3), (3, 1)] ≤ baseCost tinyM 3

-- One level of recursion.
#guard ccTime [(1, 2), (3, 4), (2, 3), (4, 1)] ≤ oneLevel 4
#guard ccTime [(1, 2), (3, 4), (5, 6), (2, 3), (4, 5)] ≤ oneLevel 5
#guard ccTime [(1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 1)] ≤ oneLevel 6
-- Every E₂ edge becomes a loop (G′ empty).
#guard ccTime [(1, 2), (2, 3), (1, 2), (2, 3)] ≤ oneLevel 4

-- Pinned numbers for the 6-cycle: actual cost 107, one-level bound 228 (= 2·9 + 210).
-- The slack comes mostly from `stepCost` budgeting for forests at their worst-case size
-- (|F| ≤ 2|E|); a cycle's forests are much smaller.
#guard (ccTime [(1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 1)], baseCost tinyM 3,
  stepCost tinyM 6) == (107, 9, 210)

/-! ## Machines with B > 1

Blocks of 2 and 3 records, with edge counts that aren't multiples of B, so partial last
blocks count. -/

/-- M = 6, B = 2, k = 2: (k + 1)·B = 6 ≤ M, B ∣ M. -/
def m6 : Machine :=
  { M := 6, B := 2, k := 2, c := 2,
    B_pos := by decide, two_le_k := by decide, two_le_c := by decide,
    B_dvd_M := by decide, merge_fits := by decide }

/-- M = 9, B = 3, k = 2: (k + 1)·B = 9 ≤ M, B ∣ M. -/
def m9 : Machine :=
  { M := 9, B := 3, k := 2, c := 2,
    B_pos := by decide, two_le_k := by decide, two_le_c := by decide,
    B_dvd_M := by decide, merge_fits := by decide }

/-- The cost of `cc E` alone on machine `P` with costs equal to the budgets (the initial `store`
subtracted). -/
def ccTimeOn (P : Machine) (E : List (Nat × Nat)) : Nat :=
  let x : TimeM ℕ Unit := do
    let ⟨s, _⟩ ← ExtMem.store (S := ModelStream P (budget P)) E
    let _ ← cc s
    pure ()
  x.time - P.scan E.length

/-- One level of the recurrence on `P`, for M < n ≤ 2M (both recursive calls are base
cases on at most ⌈n/2⌉ edges). -/
def oneLevelOn (P : Machine) (n : Nat) : Nat :=
  2 * baseCost P (n - n / 2) + stepCost P n

/-- A path 1 – 2 – … – (k+1), as k edges. -/
def path (k : Nat) : List (Nat × Nat) := (List.range k).map fun i => (i + 1, i + 2)

/-- A cycle on k vertices, as k edges. -/
def cycle (k : Nat) : List (Nat × Nat) := (path (k - 1)) ++ [(k, 1)]

/-- E₁ is the path 1 – 2 – 3 – 4 (the first 3 of 7 edges); every E₂ edge lies inside it,
so contraction turns all of E₂ into loops and G′ is empty. -/
def loops7 : List (Nat × Nat) := path 3 ++ [(1, 3), (2, 4), (4, 1), (3, 2)]

/-- E₁ is the path 1 – … – 7 (the first 6 of 13 edges); every E₂ edge lies inside it, so
G′ is empty. -/
def loops13 : List (Nat × Nat) :=
  path 6 ++ [(1, 7), (2, 5), (3, 6), (4, 1), (7, 2), (5, 3), (6, 4)]

/-! ### M = 6, B = 2 -/

-- Base case (|E| ≤ 6), including an odd edge count.
#guard ccTimeOn m6 (path 5) ≤ baseCost m6 5
#guard ccTimeOn m6 (cycle 6) ≤ baseCost m6 6

-- One level (6 < |E| ≤ 12), including odd edge counts and an empty G′.
#guard ccTimeOn m6 (cycle 7) ≤ oneLevelOn m6 7
#guard ccTimeOn m6 (path 9) ≤ oneLevelOn m6 9
#guard ccTimeOn m6 (cycle 11) ≤ oneLevelOn m6 11
#guard ccTimeOn m6 (cycle 12) ≤ oneLevelOn m6 12
#guard ccTimeOn m6 loops7 ≤ oneLevelOn m6 7

-- Pinned (actual cost, baseCost ⌈n/2⌉, stepCost n): the 7-cycle (bound 2·6 + 139 = 151),
-- the 12-cycle (bound 2·9 + 210 = 228), and `loops7` (same bound as the 7-cycle).
#guard (ccTimeOn m6 (cycle 7), baseCost m6 4, stepCost m6 7) == (75, 6, 139)
#guard (ccTimeOn m6 (cycle 12), baseCost m6 6, stepCost m6 12) == (114, 9, 210)
#guard ccTimeOn m6 loops7 == 58

/-! ### M = 9, B = 3 -/

-- Base case (|E| ≤ 9), edge counts not multiples of 3.
#guard ccTimeOn m9 (path 8) ≤ baseCost m9 8
#guard ccTimeOn m9 (cycle 4) ≤ baseCost m9 4

-- One level (9 < |E| ≤ 18), including an empty G′.
#guard ccTimeOn m9 (cycle 11) ≤ oneLevelOn m9 11
#guard ccTimeOn m9 (path 14) ≤ oneLevelOn m9 14
#guard ccTimeOn m9 (cycle 18) ≤ oneLevelOn m9 18
#guard ccTimeOn m9 loops13 ≤ oneLevelOn m9 13

-- Pinned: the 11-cycle (bound 2·6 + 140 = 152) and `loops13` (bound 2·8 + 179 = 195).
#guard (ccTimeOn m9 (cycle 11), baseCost m9 6, stepCost m9 11) == (76, 6, 140)
#guard (ccTimeOn m9 loops13, baseCost m9 7, stepCost m9 13) == (69, 8, 179)

/-! ### `baseCost_le_stepCost` on numbers -/

#guard (List.range 40).all fun n => baseCost m6 n ≤ stepCost m6 n
#guard (List.range 40).all fun n => baseCost m9 n ≤ stepCost m9 n

/-! ## The recurrence -/

/-- info: 'ExtCC.ccBound_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ccBound_of_le

/-- info: 'ExtCC.ccBound_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ccBound_of_lt

/-- info: 'ExtCC.ccBound_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ccBound_mono

/-- info: 'ExtCC.time_cc_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms time_cc_le

example (P : Machine) (E : ModelStream P (budget P) (Nat × Nat)) :
    (cc E).time ≤ ccBound P (ExtMem.length E) :=
  time_cc_le (budget_within P) E

example (P : Machine) {a b : Nat} (h : a ≤ b) : ccBound P a ≤ ccBound P b :=
  ccBound_mono P h

/-- A path on k + 1 vertices followed by the same edges reversed (2k edges). E₁ is the
path, so every E₂ edge becomes a loop and G′ is empty. -/
def pathBack (k : Nat) : List (Nat × Nat) := path k ++ (path k).map Prod.swap

/-! ### At least two levels of recursion (|E| > 2M)

Pinned (actual cost, `ccBound`). Each list: a cycle, a longer path (three or more
levels), and a `pathBack` graph (G′ empty at the top level). -/

-- M = 3, B = 1.
#guard [(ccTimeOn tinyM (cycle 10), ccBound tinyM 10),
  (ccTimeOn tinyM (path 13), ccBound tinyM 13),
  (ccTimeOn tinyM (pathBack 7), ccBound tinyM 14)] ==
  [(407, 860), (682, 2005), (555, 2040)]

-- M = 6, B = 2.
#guard [(ccTimeOn m6 (cycle 13), ccBound m6 13),
  (ccTimeOn m6 (cycle 25), ccBound m6 25),
  (ccTimeOn m6 (pathBack 13), ccBound m6 26)] ==
  [(211, 623), (645, 1969), (554, 1971)]

-- M = 9, B = 3.
#guard [(ccTimeOn m9 (cycle 22), ccBound m9 22),
  (ccTimeOn m9 (path 40), ccBound m9 40),
  (ccTimeOn m9 (pathBack 10), ccBound m9 20)] ==
  [(335, 663), (1074, 2019), (223, 625)]

-- The same inequalities, stated as the theorem does.
#guard ccTimeOn tinyM (path 13) ≤ ccBound tinyM 13
#guard ccTimeOn m6 (cycle 25) ≤ ccBound m6 25
#guard ccTimeOn m9 (path 40) ≤ ccBound m9 40
#guard ccTimeOn tinyM (pathBack 7) ≤ ccBound tinyM 14
#guard ccTimeOn m6 (pathBack 13) ≤ ccBound m6 26
#guard ccTimeOn m9 (pathBack 10) ≤ ccBound m9 20

/-! ### `ccBound_mono` on numbers

`stepCost` depends on k and c through `sort`, so the machines include k = 3 and c = 3. -/

/-- M = 8, B = 2, k = 3, c = 2: (k + 1)·B = 8 ≤ M, B ∣ M. -/
def m8k3 : Machine :=
  { M := 8, B := 2, k := 3, c := 2,
    B_pos := by decide, two_le_k := by decide, two_le_c := by decide,
    B_dvd_M := by decide, merge_fits := by decide }

/-- M = 4, B = 1, k = 3, c = 3: (k + 1)·B = 4 ≤ M, B ∣ M. -/
def m4c3 : Machine :=
  { M := 4, B := 1, k := 3, c := 3,
    B_pos := by decide, two_le_k := by decide, two_le_c := by decide,
    B_dvd_M := by decide, merge_fits := by decide }

/-- `ccBound P` is monotone on 0, …, `N`. -/
def monoUpTo (P : Machine) (N : Nat) : Bool :=
  (List.range N).all fun n => ccBound P n ≤ ccBound P (n + 1)

-- Several recursion levels and thresholds: n < 300 gives up to seven levels of recursion
-- on M = 3 and M = 4.
#guard monoUpTo tinyM 300
#guard monoUpTo m4c3 300
#guard monoUpTo m6 100
#guard monoUpTo m9 100
#guard monoUpTo m8k3 100

-- At the threshold M → M + 1, from a base case to a recursive step
-- (`baseCost_le_stepCost`).
#guard [tinyM, m6, m9, m8k3, m4c3].all fun P => ccBound P P.M ≤ ccBound P (P.M + 1)
