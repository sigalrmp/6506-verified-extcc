module

public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Data.Nat.Log

/-!
# The cost model

`Machine` holds the parameters of the external-memory machine that the proof model
charges against, and the charges it determines (`scan`, `sort`). All sizes are counted in
records. `Costs` is what the proof model actually charges per operation, and
`WithinCharges P C` says those costs stay within `P`'s charges.

The proof model (`ModelStream P C` with `TimeM ℕ`, in `ExtCC/Stream.lean`) takes a
machine `P` and a cost assignment `C`; the I/O theorems assume `C` stays within the
charges `P` determines.
-/

@[expose] public section

namespace ExtCC

/-- Parameters of the external-memory machine. The constraints are what make the charges
meaningful: without them the model could describe a machine that does I/O for free, or a
sort that costs no more than a scan. -/
structure Machine where
  /-- Memory size, in records. -/
  M : Nat
  /-- Block size, in records: one I/O transfers one block. -/
  B : Nat
  /-- Merge fan-in of the external sort: each merge pass merges up to `k` runs. -/
  k : Nat
  /-- The sort's constant factor: each pass of the sort is charged `c` scans. -/
  c : Nat
  /-- B ≥ 1. With B = 0 every scan would cost ⌈N/0⌉ = 0 (Lean's `N / 0 = 0`). -/
  B_pos : 0 < B
  /-- k ≥ 2. With k ≤ 1 the sort's log is 0 (`Nat.clog 1 _ = 0`), so a sort would cost no
  more than a scan. -/
  two_le_k : 2 ≤ k
  /-- c ≥ 2. Each pass of an external merge sort reads and writes every block, so with
  writes charged no real sort costs less than 2 scans per pass. -/
  two_le_c : 2 ≤ c
  /-- Memory is a whole number of blocks, `M / B`. -/
  B_dvd_M : B ∣ M
  /-- A k-way merge fits: `k` input buffers and one output buffer, a block each.
  Justifies the sort charge, and is where M ≥ 1 comes from (`M_pos`). -/
  merge_fits : (k + 1) * B ≤ M

namespace Machine

/-- M ≥ 1, since M ≥ (k + 1)·B ≥ 3. This is `ExtMem.memSize_pos` for the proof model. -/
theorem M_pos (P : Machine) : 0 < P.M :=
  Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos P.k) P.B_pos) P.merge_fits

/-- Charge for reading or writing a stream of `n` records: ⌈n/B⌉ block transfers. -/
def scan (P : Machine) (n : Nat) : Nat := n ⌈/⌉ P.B

/-- Scanning more records never costs less. Lets a bound on a stream's length (e.g. the
output of a `filterMap`) bound its scan charge. -/
theorem scan_mono (P : Machine) {a b : Nat} (h : a ≤ b) : P.scan a ≤ P.scan b := by
  simp only [scan, Nat.ceilDiv_eq_add_pred_div]
  exact Nat.div_le_div_right (by omega)

/-- Charge for sorting `n` records: `c · ⌈n/B⌉ · (1 + ⌈log_k ⌈n/M⌉⌉)`. External merge sort
first forms ⌈n/M⌉ sorted runs of M records (the `1`), then merges them `k` at a time, one
pass per merge level (`Nat.clog k`). Each pass reads and writes every block: 2 scans, so
`c = 2` is exact for a standard merge sort (runs start on block boundaries since B ∣ M). -/
def sort (P : Machine) (n : Nat) : Nat :=
  P.c * P.scan n * (1 + Nat.clog P.k (n ⌈/⌉ P.M))

/-- Sorting more records never costs less: both the scan and the number of merge levels
grow with `n`. -/
theorem sort_mono (P : Machine) {a b : Nat} (h : a ≤ b) : P.sort a ≤ P.sort b := by
  have hrun : a ⌈/⌉ P.M ≤ b ⌈/⌉ P.M := by
    simp only [Nat.ceilDiv_eq_add_pred_div]
    exact Nat.div_le_div_right (by omega)
  unfold sort
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (P.scan_mono h))
    (Nat.add_le_add_left (Nat.clog_mono_right _ hrun) 1)

end Machine

/-- The cost the proof model charges for each stream operation, as a function of the
lengths of the streams it reads and writes: one argument per stream, inputs first. An
operation's cost may depend only on these lengths, not on the records themselves.

`length` is free and has no field. -/
structure Costs where
  /-- Input, output. -/
  sortBy : Nat → Nat → Nat
  /-- Input, output. -/
  filterMap : Nat → Nat → Nat
  /-- Input, first half, second half. -/
  split : Nat → Nat → Nat → Nat
  /-- First input, second input, output. -/
  append : Nat → Nat → Nat → Nat
  /-- Left input `as`, right input `bs`, output. -/
  mergeJoin : Nat → Nat → Nat → Nat
  /-- Input (the result is in memory, not a stream). -/
  load : Nat → Nat
  /-- Output (the argument is in memory, not a stream). -/
  store : Nat → Nat

/-- The costs `C` stay within the charges of machine `P`: a sort costs at most `P.sort` of
its input, and every other operation at most a scan of each stream it reads and each it
writes. The I/O theorems take this as a hypothesis ("primitives stay under their
charges"). -/
structure WithinCharges (P : Machine) (C : Costs) : Prop where
  sortBy : ∀ i o, C.sortBy i o ≤ P.sort i
  filterMap : ∀ i o, C.filterMap i o ≤ P.scan i + P.scan o
  split : ∀ i o₁ o₂, C.split i o₁ o₂ ≤ P.scan i + P.scan o₁ + P.scan o₂
  append : ∀ i₁ i₂ o, C.append i₁ i₂ o ≤ P.scan i₁ + P.scan i₂ + P.scan o
  mergeJoin : ∀ a b o, C.mergeJoin a b o ≤ P.scan a + P.scan b + P.scan o
  load : ∀ i, C.load i ≤ P.scan i
  store : ∀ o, C.store o ≤ P.scan o

/-- Each operation costs exactly its charge. -/
def exactCosts (P : Machine) : Costs where
  sortBy i _ := P.sort i
  filterMap i o := P.scan i + P.scan o
  split i o₁ o₂ := P.scan i + P.scan o₁ + P.scan o₂
  append i₁ i₂ o := P.scan i₁ + P.scan i₂ + P.scan o
  mergeJoin a b o := P.scan a + P.scan b + P.scan o
  load i := P.scan i
  store o := P.scan o

/-- The hypothesis `WithinCharges` can be met, so the I/O theorems are not vacuous. -/
theorem exactCosts_within (P : Machine) : WithinCharges P (exactCosts P) where
  sortBy _ _ := Nat.le_refl _
  filterMap _ _ := Nat.le_refl _
  split _ _ _ := Nat.le_refl _
  append _ _ _ := Nat.le_refl _
  mergeJoin _ _ _ := Nat.le_refl _
  load _ := Nat.le_refl _
  store _ := Nat.le_refl _

end ExtCC
