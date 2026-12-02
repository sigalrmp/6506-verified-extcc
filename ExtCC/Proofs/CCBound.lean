module

public import ExtCC.CC
public import ExtCC.Proofs.IO

/-!
# I/O bound for Algorithm CC: the recurrence

The cost of `cc E` on the proof model, under `WithinBudget P C`, bounded by Lemma 4.1's
recurrence T(E) ≤ 2·T(⌈E/2⌉) + O(sort(E)) with explicit constants (`time_cc_le`). The
closed form of T is not proved here.

One call of `cc`:
* **Base case** (|E| ≤ M): `load` E, then `store` at most 2|E| arcs. At most
  `baseCost P |E|` = scan(|E|) + scan(2|E|).
* **Recursive step** (|E| > M): the two recursive calls, plus `stepCost P |E|` for the
  rest (split, contract, relabel, append), which is ov(n) in the recurrence.

T is `ccBound`. It is monotone, which is what lets it bound the second call: that call's
input G′ has *at most* ⌈n/2⌉ edges, a number that depends on the data (how many loops
contraction drops).

Proofs: `rw [cc]` unfolds one call, `simp` with the cost lemmas gives the exact cost as a
sum, and `omega` bounds each term by its budget; `time_cc_le` is a strong induction on |E|.
-/

public section

namespace ExtCC

open Cslib.Algorithms.Lean

/-- Budget for the base case on n edges: `load` reads n edges, `store` writes the forest,
which has at most 2n arcs (`length_baseForest_le`). -/
@[expose] def baseCost (P : Machine) (n : Nat) : Nat :=
  P.scan n + P.scan (2 * n)

/-- ov(n): the budget for one recursive step of `cc` on n > M edges, apart from the two
recursive calls. One group of terms per operation, with h = ⌈n/2⌉ = n - ⌊n/2⌋ and each
stream length bounded in terms of n:

* split E into E₁ (⌊n/2⌋ edges) and E₂ (h edges);
* contract F₁ E₂ (`time_contract_le`), with |F₁| ≤ 2|E₁| ≤ n and |E₂| = h;
* relabel F′ F₁ (`time_relabel_le`), with |F′| ≤ 2|G′| ≤ 2h and |F₁| ≤ n;
* append F′ R, with |R| = |F₁| ≤ n and output |F′| + |R| ≤ 2h + 2⌊n/2⌋ = 2n. -/
@[expose] def stepCost (P : Machine) (n : Nat) : Nat :=
  -- split
  (P.scan n + P.scan (n / 2) + P.scan (n - n / 2)) +
  -- contract F₁ E₂
  (P.sort n + 2 * P.sort (n - n / 2) +
    2 * (2 * P.scan (n - n / 2) + P.scan n) + 2 * P.scan (n - n / 2)) +
  -- relabel F′ F₁
  (P.sort (2 * (n - n / 2)) + 2 * P.sort n +
    2 * (2 * P.scan n + P.scan (2 * (n - n / 2)))) +
  -- append F′ R
  (P.scan (2 * (n - n / 2)) + P.scan n + P.scan (2 * n))

theorem baseCost_mono (P : Machine) {a b : Nat} (h : a ≤ b) :
    baseCost P a ≤ baseCost P b := by
  unfold baseCost
  have := P.scan_mono h
  have := P.scan_mono (Nat.mul_le_mul_left 2 h)
  omega

theorem stepCost_mono (P : Machine) {a b : Nat} (h : a ≤ b) :
    stepCost P a ≤ stepCost P b := by
  have h2 : a / 2 ≤ b / 2 := Nat.div_le_div_right h
  have hc : a - a / 2 ≤ b - b / 2 := by omega
  have := P.scan_mono h
  have := P.scan_mono h2
  have := P.scan_mono hc
  have := P.scan_mono (Nat.mul_le_mul_left 2 hc)
  have := P.scan_mono (Nat.mul_le_mul_left 2 h)
  have := P.sort_mono h
  have := P.sort_mono hc
  have := P.sort_mono (Nat.mul_le_mul_left 2 hc)
  unfold stepCost
  omega

/-- A recursive step costs at least a base case on the same number of edges. This makes
the recurrence T(n) ≤ 2·T(⌈n/2⌉) + stepCost(n) (base case `baseCost` for n ≤ M) monotone
across the threshold: T(M) = baseCost(M) ≤ baseCost(M + 1) ≤ stepCost(M + 1) ≤ T(M + 1). -/
theorem baseCost_le_stepCost (P : Machine) (n : Nat) : baseCost P n ≤ stepCost P n := by
  unfold baseCost stepCost
  omega

/-- **Base case cost.** `baseCase E` costs at most `baseCost P |E|`. -/
theorem time_baseCase_le {P : Machine} {C : Costs} (hC : WithinBudget P C)
    (E : ModelStream P C (Nat × Nat)) (h : ExtMem.length E ≤ ExtMem.memSize (ModelStream P C)) :
    (baseCase E h).time ≤ baseCost P (ExtMem.length E) := by
  have hF : (baseForest (ExtMem.load E h).ret.1).length ≤ 2 * ExtMem.length E := by
    simpa using length_baseForest_le (ExtMem.load E h).ret.1
  simp only [baseCase, TimeM.time_bind, TimeM.time_pure, ModelStream.time_load,
    ModelStream.time_store]
  have hl := hC.load (ExtMem.length E)
  have hs := hC.store (baseForest (ExtMem.load E h).ret.1).length
  simp only [budget] at hl hs
  have := P.scan_mono hF
  unfold baseCost
  omega

/-- **`cc` in the base case** (|E| ≤ M): at most `baseCost P |E|`. -/
theorem time_cc_base_le {P : Machine} {C : Costs} (hC : WithinBudget P C)
    (E : ModelStream P C (Nat × Nat)) (h : ExtMem.length E ≤ P.M) :
    (cc E).time ≤ baseCost P (ExtMem.length E) := by
  have h' : ExtMem.length E ≤ ExtMem.memSize (ModelStream P C) := h
  rw [cc]
  simp only [h', ↓reduceDIte]
  exact time_baseCase_le hC E h'

/-- **One recursive step of `cc`** (|E| = n > M): the cost of `cc E` is at most the costs
of its two recursive calls, `cc E₁` and `cc G′`, plus `stepCost P n`. E₁ has exactly
⌊n/2⌋ edges; G′ has at most ⌈n/2⌉ (fewer if contraction drops loops, which depends on
the data). The existential keeps only these lengths; the witnesses are the streams `cc`
recurses on. -/
theorem time_cc_step_le {P : Machine} {C : Costs} (hC : WithinBudget P C)
    (E : ModelStream P C (Nat × Nat)) (h : P.M < ExtMem.length E) :
    ∃ E₁ G' : ModelStream P C (Nat × Nat),
      ExtMem.length E₁ = ExtMem.length E / 2 ∧
      ExtMem.length G' ≤ ExtMem.length E - ExtMem.length E / 2 ∧
      (cc E).time ≤ (cc E₁).time + (cc G').time + stepCost P (ExtMem.length E) := by
  -- The streams of one step, named as in `cc`.
  set n := ExtMem.length E with hn
  let E₁ := (ExtMem.split E).ret.1.1
  let E₂ := (ExtMem.split E).ret.1.2
  let F₁ := (cc E₁).ret.1
  let G' := (contract F₁ E₂).ret.1
  let F' := (cc G').ret.1
  let R := (relabel F' F₁).ret.1
  -- Their lengths, from the size facts each step returns.
  have hE₁ : ExtMem.length E₁ = n / 2 := ModelStream.length_ret_split_fst E
  have hE₂ : ExtMem.length E₂ = n - n / 2 := ModelStream.length_ret_split_snd E
  have hF₁ : ExtMem.length F₁ ≤ 2 * ExtMem.length E₁ := (cc E₁).ret.2
  have hG' : ExtMem.length G' ≤ ExtMem.length E₂ := (contract F₁ E₂).ret.2
  have hF' : ExtMem.length F' ≤ 2 * ExtMem.length G' := (cc G').ret.2
  have hR : ExtMem.length R = ExtMem.length F₁ := (relabel F' F₁).ret.2
  refine ⟨E₁, G', by omega, by omega, ?_⟩
  -- The exact cost of one step.
  have h' : ¬ ExtMem.length E ≤ ExtMem.memSize (ModelStream P C) := Nat.not_le.mpr h
  have hcost : (cc E).time =
      C.split n (n / 2) (n - n / 2) + ((cc E₁).time + ((contract F₁ E₂).time +
        ((cc G').time + ((relabel F' F₁).time +
          (C.append (ExtMem.length F') (ExtMem.length R)
            (ExtMem.length F' + ExtMem.length R) + 0))))) := by
    rw [cc]
    simp only [h', ↓reduceDIte, TimeM.time_bind, TimeM.time_pure, ModelStream.time_split,
      ModelStream.time_append]
    rfl
  -- Each operation within its budget.
  have hsplit := hC.split n (n / 2) (n - n / 2)
  have hcon := time_contract_le hC F₁ E₂
  have hrel := time_relabel_le hC F' F₁
  have happ := hC.append (ExtMem.length F') (ExtMem.length R)
    (ExtMem.length F' + ExtMem.length R)
  simp only [budget] at hsplit happ
  -- Replace each length by its bound in terms of n.
  have hF₁n : ExtMem.length F₁ ≤ n := by omega
  have hF'n : ExtMem.length F' ≤ 2 * (n - n / 2) := by omega
  have := P.sort_mono hF₁n
  have := P.scan_mono hF₁n
  have := P.sort_mono hF'n
  have := P.scan_mono hF'n
  have := P.scan_mono (show ExtMem.length R ≤ n by omega)
  have := P.scan_mono (show ExtMem.length F' + ExtMem.length R ≤ 2 * n by omega)
  have := congrArg P.sort hE₂
  have := congrArg P.scan hE₂
  unfold stepCost
  simp only [← hn]
  omega

/-! ### The recurrence -/

/-- T(n), the bound on `cc`'s cost for n edges (Lemma 4.1's recurrence, with explicit
constants): `baseCost P n` if n ≤ M, else 2·T(⌈n/2⌉) + `stepCost P n`. -/
def ccBound (P : Machine) (n : Nat) : Nat :=
  if n ≤ P.M then baseCost P n else 2 * ccBound P (n - n / 2) + stepCost P n
termination_by n
decreasing_by have := P.M_pos; omega

theorem ccBound_of_le (P : Machine) {n : Nat} (h : n ≤ P.M) :
    ccBound P n = baseCost P n := by
  rw [ccBound]
  simp only [h, ↓reduceIte]

theorem ccBound_of_lt (P : Machine) {n : Nat} (h : P.M < n) :
    ccBound P n = 2 * ccBound P (n - n / 2) + stepCost P n := by
  rw [ccBound]
  simp only [Nat.not_le.mpr h, ↓reduceIte]

/-- T is monotone. Across the threshold this is `baseCost_le_stepCost`; above it, by
induction, since ⌈a/2⌉ ≤ ⌈b/2⌉. -/
theorem ccBound_mono (P : Machine) {a b : Nat} (h : a ≤ b) : ccBound P a ≤ ccBound P b := by
  induction b using Nat.strong_induction_on generalizing a with
  | _ b ih =>
    have hM := P.M_pos
    by_cases hb : b ≤ P.M
    · rw [ccBound_of_le P (by omega), ccBound_of_le P hb]
      exact baseCost_mono P h
    · rw [ccBound_of_lt P (by omega : P.M < b)]
      by_cases ha : a ≤ P.M
      · rw [ccBound_of_le P ha]
        have := baseCost_mono P h
        have := baseCost_le_stepCost P b
        omega
      · rw [ccBound_of_lt P (by omega : P.M < a)]
        have := ih (b - b / 2) (by omega) (a := a - a / 2) (by omega)
        have := stepCost_mono P h
        omega

/-- **I/O bound for Algorithm CC, as a recurrence** (Lemma 4.1): under `WithinBudget P C`,
`cc E` costs at most T(|E|) = `ccBound P |E|`. This is the paper's
T(E) ≤ 2·T(⌈E/2⌉) + O(sort(E)) with the recursion stopping once E ≤ M, with ov(E) =
`stepCost` and the base case `baseCost`. Both recursive calls are on at most ⌈|E|/2⌉
edges (`time_cc_step_le`), and T is monotone (`ccBound_mono`). -/
theorem time_cc_le {P : Machine} {C : Costs} (hC : WithinBudget P C)
    (E : ModelStream P C (Nat × Nat)) : (cc E).time ≤ ccBound P (ExtMem.length E) := by
  suffices h : ∀ n (E : ModelStream P C (Nat × Nat)), ExtMem.length E = n →
      (cc E).time ≤ ccBound P n from h _ E rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro E hE
    have hM := P.M_pos
    by_cases hn : n ≤ P.M
    · rw [ccBound_of_le P hn, ← hE]
      exact time_cc_base_le hC E (hE ▸ hn)
    · obtain ⟨E₁, G', h₁, h₂, ht⟩ := time_cc_step_le hC E (by omega)
      rw [hE] at h₁ h₂
      have hs : stepCost P (ExtMem.length E) = stepCost P n := by rw [hE]
      rw [ccBound_of_lt P (by omega)]
      have i₁ := ih _ (by omega) E₁ rfl
      have i₂ := ih _ (by omega) G' rfl
      have m₁ := ccBound_mono P (show ExtMem.length E₁ ≤ n - n / 2 by omega)
      have m₂ := ccBound_mono P h₂
      omega

end ExtCC
