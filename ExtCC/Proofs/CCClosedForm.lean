module

public import ExtCC.Proofs.CCBound
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Closed form of `cc`'s I/O bound

Solves the recurrence `ccBound` (T(n)) as in the paper's proof of Lemma 4.1, giving
`time_cc_le_affine`: (cc E).time ≤ (200 + 64·⌈log₂ ⌈|E|/M⌉⌉)·sort(|E|), and the
one-constant form `time_cc_le_closed`: (cc E).time ≤ 200·sort(|E|)·(1 + ⌈log₂ ⌈|E|/M⌉⌉).

First the recurrence is unrolled level by level: level j has 2^j subproblems of at most
⌈n/2^j⌉ edges, each paying `stepCost`, and after d = ⌈log₂ ⌈n/M⌉⌉ levels every subproblem
fits in memory and pays `baseCost` (`ccBound_le_levels`; `ccBound_eq_levels` for
equality). Then each level is bounded by a multiple of sort(n), with the ceilings costing
at most one extra block per subproblem.

Subproblem sizes are written `n ⌈/⌉ 2 ^ j`; `ccBound` recurses on `n - n / 2`, which is
`n ⌈/⌉ 2` (`ceilDiv_two_pow_succ`).
-/

public section

namespace ExtCC

/-- Halving ⌈n/2^j⌉ (rounding up, as `ccBound` does) gives ⌈n/2^(j+1)⌉. -/
theorem ceilDiv_two_pow_succ (n j : Nat) :
    n ⌈/⌉ 2 ^ j - n ⌈/⌉ 2 ^ j / 2 = n ⌈/⌉ 2 ^ (j + 1) := by
  have ha : 0 < 2 ^ j := Nat.pow_pos (by decide)
  simp only [Nat.ceilDiv_eq_add_pred_div, Nat.pow_succ]
  generalize 2 ^ j = a at *
  -- ⌈n/2a⌉ = ⌈⌈n/a⌉/2⌉: (n + 2a - 1) / a = (n + a - 1) / a + 1.
  rw [← Nat.div_div_eq_div_mul,
    show n + a * 2 - 1 = n + a - 1 + a by omega, Nat.add_div_right _ ha]
  generalize (n + a - 1) / a = x
  omega

/-- One step of the recurrence, for every n: below the threshold, `baseCost ≤ stepCost`
makes the recursive form an upper bound too. -/
theorem ccBound_le_step (P : Machine) (m : Nat) :
    ccBound P m ≤ stepCost P m + 2 * ccBound P (m - m / 2) := by
  by_cases h : m ≤ P.M
  · rw [ccBound_of_le P h]
    have := baseCost_le_stepCost P m
    omega
  · rw [ccBound_of_lt P (by omega)]
    omega

/-- **The recurrence unrolled i levels**: T(n) ≤ Σ_{j<i} 2^j·stepCost(⌈n/2^j⌉) +
2^i·T(⌈n/2^i⌉). -/
theorem ccBound_le_unroll (P : Machine) (n i : Nat) :
    ccBound P n ≤ (∑ j ∈ Finset.range i, 2 ^ j * stepCost P (n ⌈/⌉ 2 ^ j)) +
      2 ^ i * ccBound P (n ⌈/⌉ 2 ^ i) := by
  induction i with
  | zero => simp [Nat.ceilDiv_eq_add_pred_div]
  | succ i ih =>
    have hstep := ccBound_le_step P (n ⌈/⌉ 2 ^ i)
    rw [ceilDiv_two_pow_succ] at hstep
    have hpow : 2 ^ (i + 1) * ccBound P (n ⌈/⌉ 2 ^ (i + 1)) =
        2 ^ i * (2 * ccBound P (n ⌈/⌉ 2 ^ (i + 1))) := by
      rw [← Nat.mul_assoc, ← Nat.pow_succ]
    rw [Finset.sum_range_succ, hpow]
    have := Nat.mul_le_mul_left (2 ^ i) hstep
    rw [Nat.mul_add] at this
    omega

/-- After d = ⌈log₂ ⌈n/M⌉⌉ halvings, a subproblem fits in memory: ⌈n/2^d⌉ ≤ M. -/
theorem ceilDiv_two_pow_clog_le (P : Machine) (n : Nat) :
    n ⌈/⌉ 2 ^ Nat.clog 2 (n ⌈/⌉ P.M) ≤ P.M := by
  rw [ceilDiv_le_iff_le_mul (Nat.pow_pos (by decide))]
  calc n ≤ P.M * (n ⌈/⌉ P.M) := le_smul_ceilDiv P.M_pos
    _ ≤ P.M * 2 ^ Nat.clog 2 (n ⌈/⌉ P.M) :=
        Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide) _)
    _ = 2 ^ Nat.clog 2 (n ⌈/⌉ P.M) * P.M := Nat.mul_comm _ _

/-- **Per-level form of `cc`'s I/O bound** (the paper's proof of Lemma 4.1): with
d = ⌈log₂ ⌈n/M⌉⌉, level j < d has 2^j subproblems of at most ⌈n/2^j⌉ edges, each
costing at most `stepCost`, and the 2^d leaves have at most ⌈n/2^d⌉ ≤ M edges each,
costing at most `baseCost`. With `time_cc_le`, this bounds `(cc E).time`. -/
theorem ccBound_le_levels (P : Machine) (n : Nat) :
    ccBound P n ≤
      (∑ j ∈ Finset.range (Nat.clog 2 (n ⌈/⌉ P.M)), 2 ^ j * stepCost P (n ⌈/⌉ 2 ^ j)) +
        2 ^ Nat.clog 2 (n ⌈/⌉ P.M) *
          baseCost P (n ⌈/⌉ 2 ^ Nat.clog 2 (n ⌈/⌉ P.M)) := by
  have h := ccBound_le_unroll P n (Nat.clog 2 (n ⌈/⌉ P.M))
  rwa [ccBound_of_le P (ceilDiv_two_pow_clog_le P n)] at h

/-! ### The per-level form is exact -/

/-- Above the last level, subproblems don't fit: for j < d = ⌈log₂ ⌈n/M⌉⌉,
⌈n/2^j⌉ > M. -/
theorem lt_ceilDiv_two_pow (P : Machine) {n j : Nat} (hj : j < Nat.clog 2 (n ⌈/⌉ P.M)) :
    P.M < n ⌈/⌉ 2 ^ j := by
  have h1 : 2 ^ j < n ⌈/⌉ P.M := by
    by_contra h
    have := (Nat.clog_le_iff_le_pow (b := 2) (by decide)).mpr (Nat.not_lt.mp h)
    omega
  by_contra h2
  have h3 := (ceilDiv_le_iff_le_mul (Nat.pow_pos (by decide) : 0 < 2 ^ j)).mp
    (Nat.not_lt.mp h2)
  have h4 : n ⌈/⌉ P.M ≤ 2 ^ j := by
    rw [ceilDiv_le_iff_le_mul P.M_pos, Nat.mul_comm]
    exact h3
  omega

/-- `ccBound_le_unroll` is an equality for i ≤ d: every level above d is a recursive
step. -/
theorem ccBound_eq_unroll (P : Machine) (n : Nat) {i : Nat}
    (hi : i ≤ Nat.clog 2 (n ⌈/⌉ P.M)) :
    ccBound P n = (∑ j ∈ Finset.range i, 2 ^ j * stepCost P (n ⌈/⌉ 2 ^ j)) +
      2 ^ i * ccBound P (n ⌈/⌉ 2 ^ i) := by
  induction i with
  | zero => simp [Nat.ceilDiv_eq_add_pred_div]
  | succ i ih =>
    have hstep := ccBound_of_lt P (lt_ceilDiv_two_pow P (n := n) (j := i) (by omega))
    rw [ceilDiv_two_pow_succ] at hstep
    rw [ih (by omega), hstep, Finset.sum_range_succ, Nat.pow_succ]
    ring

/-- **The per-level form is exact**: T(n) equals the sum in `ccBound_le_levels`. -/
theorem ccBound_eq_levels (P : Machine) (n : Nat) :
    ccBound P n =
      (∑ j ∈ Finset.range (Nat.clog 2 (n ⌈/⌉ P.M)), 2 ^ j * stepCost P (n ⌈/⌉ 2 ^ j)) +
        2 ^ Nat.clog 2 (n ⌈/⌉ P.M) *
          baseCost P (n ⌈/⌉ 2 ^ Nat.clog 2 (n ⌈/⌉ P.M)) := by
  rw [ccBound_eq_unroll P n (Nat.le_refl _), ccBound_of_le P (ceilDiv_two_pow_clog_le P n)]

/-! ### Closed form

Each bookkeeping step is its own lemma, so the constant can be tightened one step at a
time. With L(n) = 1 + ⌈log_k ⌈n/M⌉⌉ (`logFactor`, so sort(n) = c·scan(n)·L(n)) and
d = ⌈log₂ ⌈n/M⌉⌉:

1. `stepCost_le_sort`: stepCost(s) ≤ 16·sort(2s) (every stream in a step has at most 2s
   records, and a scan is at most half a sort).
2. `logFactor_two_mul_le`: L(2n) ≤ 2·L(n).
3. `pow_mul_scan_le`: 2^j·scan(2⌈n/2^j⌉) ≤ 2·scan(n) + 3·2^j (the ceilings).
4. `level_le`: level j costs at most 32·c·L(n)·(2·scan(n) + 3·2^j).
5. `two_pow_clog_le`: 2^d ≤ 2·scan(n), so the 2^j terms sum to at most 6·scan(n).
6. `leaves_le`: the 2^d leaves cost at most 16·scan(n).

Total: 64(d + 3)·sort(n) + 8·sort(n) = (200 + 64·d)·sort(n) (`ccBound_le_affine`),
at most 200·sort(n)·(1 + d) (`ccBound_le_closed`). -/

/-- A scan costs at most half a sort (c ≥ 2, and at least one pass). -/
theorem two_mul_scan_le_sort (P : Machine) (n : Nat) : 2 * P.scan n ≤ P.sort n := by
  unfold Machine.sort
  have := P.two_le_c
  calc 2 * P.scan n ≤ P.c * P.scan n := Nat.mul_le_mul_right _ this
    _ ≤ P.c * P.scan n * (1 + Nat.clog P.k (n ⌈/⌉ P.M)) := Nat.le_mul_of_pos_right _ (by omega)

/-- **Step 1.** Every stream in a recursive step on s edges has at most 2s records: six
sorts and twenty scans, each scan at most half a sort. -/
theorem stepCost_le_sort (P : Machine) (s : Nat) : stepCost P s ≤ 16 * P.sort (2 * s) := by
  have h1 : s ≤ 2 * s := by omega
  have h2 : s / 2 ≤ 2 * s := by omega
  have h3 : s - s / 2 ≤ 2 * s := by omega
  have h4 : 2 * (s - s / 2) ≤ 2 * s := by omega
  have := P.sort_mono h1
  have := P.sort_mono h3
  have := P.sort_mono h4
  have := P.scan_mono h1
  have := P.scan_mono h2
  have := P.scan_mono h3
  have := P.scan_mono h4
  have := two_mul_scan_le_sort P (2 * s)
  unfold stepCost
  omega

/-- The number of passes of a sort of n records: 1 + ⌈log_k ⌈n/M⌉⌉. -/
def logFactor (P : Machine) (n : Nat) : Nat := 1 + Nat.clog P.k (n ⌈/⌉ P.M)

theorem sort_eq (P : Machine) (n : Nat) : P.sort n = P.c * P.scan n * logFactor P n := by
  rfl

theorem logFactor_mono (P : Machine) {a b : Nat} (h : a ≤ b) :
    logFactor P a ≤ logFactor P b := by
  have hrun : a ⌈/⌉ P.M ≤ b ⌈/⌉ P.M := by
    simp only [Nat.ceilDiv_eq_add_pred_div]
    exact Nat.div_le_div_right (by omega)
  unfold logFactor
  have := Nat.clog_mono_right P.k hrun
  omega

/-- **Step 2.** Doubling the input adds at most one merge level: ⌈2n/M⌉ ≤ 2⌈n/M⌉ ≤ k⌈n/M⌉. -/
theorem logFactor_two_mul_le (P : Machine) (n : Nat) :
    logFactor P (2 * n) ≤ 2 * logFactor P n := by
  have hk := P.two_le_k
  have hM := P.M_pos
  have hrun : (2 * n) ⌈/⌉ P.M ≤ P.k ^ (1 + Nat.clog P.k (n ⌈/⌉ P.M)) := by
    rw [ceilDiv_le_iff_le_mul hM, Nat.pow_add, Nat.pow_one]
    have h1 : n ≤ P.M * (n ⌈/⌉ P.M) := le_smul_ceilDiv hM
    have h2 := Nat.le_pow_clog (b := P.k) (by omega) (n ⌈/⌉ P.M)
    have h3 : P.M * (2 * (n ⌈/⌉ P.M)) ≤ P.M * (P.k * P.k ^ Nat.clog P.k (n ⌈/⌉ P.M)) :=
      Nat.mul_le_mul_left _ (by nlinarith)
    linarith
  have := Nat.clog_le_of_le_pow hrun
  unfold logFactor
  omega

/-- **Step 3.** The ceilings at level j: 2^j copies of a scan of 2⌈n/2^j⌉ records cost at
most two scans of n plus three blocks per copy. -/
theorem pow_mul_scan_le (P : Machine) (n j : Nat) :
    2 ^ j * P.scan (2 * (n ⌈/⌉ 2 ^ j)) ≤ 2 * P.scan n + 3 * 2 ^ j := by
  have ha : 0 < 2 ^ j := Nat.pow_pos (by decide)
  have hB := P.B_pos
  generalize 2 ^ j = a at *
  -- a·⌈n/a⌉ ≤ n + a, B·⌈x/B⌉ ≤ x + B, n ≤ B·⌈n/B⌉.
  have hceil : ∀ x y : Nat, 0 < y → y * (x ⌈/⌉ y) ≤ x + y := by
    intro x y hy
    rw [Nat.ceilDiv_eq_add_pred_div, Nat.mul_comm]
    have := Nat.div_mul_le_self (x + y - 1) y
    omega
  have h1 := hceil n a ha
  have h2 := hceil (2 * (n ⌈/⌉ a)) P.B hB
  have h3 : n ≤ P.B * P.scan n := le_smul_ceilDiv hB
  unfold Machine.scan at *
  have h4 : a ≤ a * P.B := Nat.le_mul_of_pos_right _ hB
  have key : P.B * (a * ((2 * (n ⌈/⌉ a)) ⌈/⌉ P.B)) ≤ P.B * (2 * (n ⌈/⌉ P.B) + 3 * a) := by
    nlinarith [Nat.mul_le_mul_left a h2]
  exact Nat.le_of_mul_le_mul_left key hB

/-- **Step 4.** Level j of the recursion (2^j subproblems of at most ⌈n/2^j⌉ edges). -/
theorem level_le (P : Machine) (n j : Nat) :
    2 ^ j * stepCost P (n ⌈/⌉ 2 ^ j) ≤
      32 * P.c * logFactor P n * (2 * P.scan n + 3 * 2 ^ j) := by
  have hs : 2 * (n ⌈/⌉ 2 ^ j) ≤ 2 * n := by
    have : n ⌈/⌉ 2 ^ j ≤ n := by
      rw [ceilDiv_le_iff_le_mul (Nat.pow_pos (by decide))]
      exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
    omega
  have hL : logFactor P (2 * (n ⌈/⌉ 2 ^ j)) ≤ 2 * logFactor P n :=
    (logFactor_mono P hs).trans (logFactor_two_mul_le P n)
  have hstep := stepCost_le_sort P (n ⌈/⌉ 2 ^ j)
  have hscan := pow_mul_scan_le P n j
  rw [sort_eq] at hstep
  calc 2 ^ j * stepCost P (n ⌈/⌉ 2 ^ j)
      ≤ 2 ^ j * (16 * (P.c * P.scan (2 * (n ⌈/⌉ 2 ^ j)) *
          logFactor P (2 * (n ⌈/⌉ 2 ^ j)))) := Nat.mul_le_mul_left _ hstep
    _ = 16 * P.c * (2 ^ j * P.scan (2 * (n ⌈/⌉ 2 ^ j))) *
          logFactor P (2 * (n ⌈/⌉ 2 ^ j)) := by ring
    _ ≤ 16 * P.c * (2 * P.scan n + 3 * 2 ^ j) * (2 * logFactor P n) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hscan) hL
    _ = 32 * P.c * logFactor P n * (2 * P.scan n + 3 * 2 ^ j) := by ring

/-- 1 + 2 + … + 2^(i-1) = 2^i - 1. -/
theorem sum_two_pow_add_one (i : Nat) : (∑ j ∈ Finset.range i, 2 ^ j) + 1 = 2 ^ i := by
  induction i with
  | zero => simp
  | succ i ih => rw [Finset.sum_range_succ, Nat.pow_succ]; omega

/-- ⌈n/M⌉ ≤ ⌈n/B⌉ = scan(n), since B ≤ M. -/
theorem ceilDiv_M_le_scan (P : Machine) (n : Nat) : n ⌈/⌉ P.M ≤ P.scan n := by
  have hBM : P.B ≤ P.M := by
    have := P.merge_fits
    have := P.two_le_k
    nlinarith
  rw [ceilDiv_le_iff_le_mul P.M_pos]
  have : n ≤ P.B * P.scan n := le_smul_ceilDiv P.B_pos
  exact this.trans (Nat.mul_le_mul_right _ hBM)

/-- **Step 5.** For n ≥ 1, 2^d ≤ 2⌈n/M⌉ ≤ 2·scan(n), with d = ⌈log₂ ⌈n/M⌉⌉. -/
theorem two_pow_clog_le (P : Machine) {n : Nat} (hn : 0 < n) :
    2 ^ Nat.clog 2 (n ⌈/⌉ P.M) ≤ 2 * P.scan n := by
  have hx : 1 ≤ n ⌈/⌉ P.M := by
    by_contra h
    have h0 : n ⌈/⌉ P.M ≤ 0 := by omega
    have := (ceilDiv_le_iff_le_mul P.M_pos).mp h0
    omega
  have hle := ceilDiv_M_le_scan P n
  by_cases h1 : n ⌈/⌉ P.M ≤ 1
  · rw [Nat.clog_of_right_le_one h1]
    omega
  · have hlt := Nat.pow_pred_clog_lt_self (b := 2) (by decide) (x := n ⌈/⌉ P.M) (by omega)
    have hpos : 0 < Nat.clog 2 (n ⌈/⌉ P.M) := Nat.clog_pos (by decide) (by omega)
    have : 2 ^ Nat.clog 2 (n ⌈/⌉ P.M) = 2 * 2 ^ (Nat.clog 2 (n ⌈/⌉ P.M)).pred := by
      rw [← Nat.pow_succ', Nat.succ_pred_eq_of_pos hpos]
    omega

/-- **Step 6.** The 2^d leaves, each a base case on at most ⌈n/2^d⌉ edges, cost at most
16·scan(n) (for n ≥ 1). -/
theorem leaves_le (P : Machine) {n : Nat} (hn : 0 < n) :
    2 ^ Nat.clog 2 (n ⌈/⌉ P.M) * baseCost P (n ⌈/⌉ 2 ^ Nat.clog 2 (n ⌈/⌉ P.M)) ≤
      16 * P.scan n := by
  have hscan := pow_mul_scan_le P n (Nat.clog 2 (n ⌈/⌉ P.M))
  have hd := two_pow_clog_le P hn
  have hmono := P.scan_mono (Nat.le_mul_of_pos_left (n ⌈/⌉ 2 ^ Nat.clog 2 (n ⌈/⌉ P.M))
    (by decide : 0 < 2))
  unfold baseCost
  generalize 2 ^ Nat.clog 2 (n ⌈/⌉ P.M) = a at *
  nlinarith

/-- **Closed form of the recurrence** (Lemma 4.1, explicit constants), with
d = ⌈log₂ ⌈n/M⌉⌉: T(n) ≤ (200 + 64·d)·sort(n).

The two constants measure different things:
- 64 is the cost of one recursion level, paid d times. It is 16·2·2: a step costs at most
  16·sort(2s) (Step 1), doubling a sort's input at most doubles its passes (Step 2), and
  the 2^j scans at level j add up to at most 2·scan(n) (Step 3).
- 200 is paid once. 192 of it is the ceilings: the 3·2^j extra blocks of Step 3, summed
  over all levels (fewer than 2^d ≤ 2·scan(n) subproblems, Step 5). The other 8 is the
  leaves (Step 6). -/
theorem ccBound_le_affine (P : Machine) (n : Nat) :
    ccBound P n ≤ (200 + 64 * Nat.clog 2 (n ⌈/⌉ P.M)) * P.sort n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [ccBound_of_le P (Nat.zero_le _)]
    have h0 := two_mul_scan_le_sort P 0
    have h1 : baseCost P 0 ≤ P.sort 0 := by
      unfold baseCost
      simp only [Nat.mul_zero]
      omega
    exact h1.trans (Nat.le_mul_of_pos_left _ (by omega))
  have hlev := ccBound_le_levels P n
  have hleaf := leaves_le P hn
  have hd := two_pow_clog_le P hn
  have hsum := sum_two_pow_add_one (Nat.clog 2 (n ⌈/⌉ P.M))
  have hscan2 := two_mul_scan_le_sort P n
  -- The internal levels: Σ_{j<d} 32·c·L·(2·scan n + 3·2^j).
  have hlevels : (∑ j ∈ Finset.range (Nat.clog 2 (n ⌈/⌉ P.M)),
      2 ^ j * stepCost P (n ⌈/⌉ 2 ^ j)) ≤
      32 * P.c * logFactor P n * (2 * Nat.clog 2 (n ⌈/⌉ P.M) * P.scan n +
        3 * ∑ j ∈ Finset.range (Nat.clog 2 (n ⌈/⌉ P.M)), 2 ^ j) := by
    calc _ ≤ ∑ j ∈ Finset.range (Nat.clog 2 (n ⌈/⌉ P.M)),
          32 * P.c * logFactor P n * (2 * P.scan n + 3 * 2 ^ j) :=
          Finset.sum_le_sum fun j _ => level_le P n j
      _ = _ := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
          simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
          rw [Finset.mul_sum]
          ring
  rw [sort_eq] at hscan2 ⊢
  generalize Nat.clog 2 (n ⌈/⌉ P.M) = d at *
  generalize (∑ j ∈ Finset.range d, 2 ^ j) = g at *
  have hL : 1 ≤ logFactor P n := by unfold logFactor; omega
  have hc := P.two_le_c
  -- With X = c·L and u = scan n: T ≤ 32·X·(2d·u + 3g) + 16u, where g < 2^d ≤ 2u.
  generalize P.scan n = u at *
  generalize logFactor P n = L at *
  have hcL : 2 ≤ P.c * L := by nlinarith
  nlinarith [Nat.mul_le_mul_left (P.c * L) (show 3 * g ≤ 6 * u by omega),
    Nat.mul_le_mul_left (d * u) hcL, Nat.mul_le_mul_left u hcL]

/-- The closed form with one constant: T(n) ≤ 200·sort(n)·(1 + ⌈log₂ ⌈n/M⌉⌉). Weaker than
`ccBound_le_affine` (64 is rounded up to 200). -/
theorem ccBound_le_closed (P : Machine) (n : Nat) :
    ccBound P n ≤ 200 * P.sort n * (1 + Nat.clog 2 (n ⌈/⌉ P.M)) := by
  have h := ccBound_le_affine P n
  have : 64 * Nat.clog 2 (n ⌈/⌉ P.M) * P.sort n ≤ 200 * Nat.clog 2 (n ⌈/⌉ P.M) * P.sort n :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  calc ccBound P n ≤ (200 + 64 * Nat.clog 2 (n ⌈/⌉ P.M)) * P.sort n := h
    _ = 200 * P.sort n + 64 * Nat.clog 2 (n ⌈/⌉ P.M) * P.sort n := by ring
    _ ≤ 200 * P.sort n + 200 * Nat.clog 2 (n ⌈/⌉ P.M) * P.sort n := by omega
    _ = 200 * P.sort n * (1 + Nat.clog 2 (n ⌈/⌉ P.M)) := by ring

/-- **I/O bound for Algorithm CC** (Lemma 4.1, with explicit constants): on the proof
model, with every primitive within its charge (`WithinCharges P C`),

(cc E).time ≤ (200 + 64 · ⌈log₂ ⌈|E|/M⌉⌉) · sort(|E|).

This is the paper's O(sort(E)·log₂(E/M)): `time_cc_le` (the recurrence) followed by
`ccBound_le_affine` (its solution). See `ccBound_le_affine` for what 200 and 64 count. -/
theorem time_cc_le_affine {P : Machine} {C : Costs} (hC : WithinCharges P C)
    (E : ModelStream P C (Nat × Nat)) :
    (cc E).time ≤
      (200 + 64 * Nat.clog 2 (ExtMem.length E ⌈/⌉ P.M)) * P.sort (ExtMem.length E) :=
  (time_cc_le hC E).trans (ccBound_le_affine P _)

/-- The I/O bound for CC with one constant:

(cc E).time ≤ 200 · sort(|E|) · (1 + ⌈log₂ ⌈|E|/M⌉⌉).

Weaker than `time_cc_le_affine`. -/
theorem time_cc_le_closed {P : Machine} {C : Costs} (hC : WithinCharges P C)
    (E : ModelStream P C (Nat × Nat)) :
    (cc E).time ≤
      200 * P.sort (ExtMem.length E) * (1 + Nat.clog 2 (ExtMem.length E ⌈/⌉ P.M)) :=
  (time_cc_le hC E).trans (ccBound_le_closed P _)

end ExtCC
