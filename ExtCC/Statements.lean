module

public import ExtCC.Proofs.CC
public import ExtCC.Proofs.CCClosedForm
public import ExtCC.Proofs.Contract
public import ExtCC.Proofs.IO

/-!
# The main results, statements only

Each `example` below writes out the full statement of a main theorem and is proved by
citing it, so Lean checks that the statement shown is exactly what is proved. No proofs
here; follow the cited name to its file for one. The axioms of every cited theorem are
pinned by tests (`#print axioms` in `ExtCCTest/Proofs/`): the standard `propext`,
`Classical.choice` and `Quot.sound`, and no `sorry`.

How to read the statements:
* Algorithm code (`relabel`, `contract`, `cc`) runs in a monad `m` on streams `S α`
  through the `ExtMem` interface (`ExtCC/ExtMem.lean`).
* Correctness holds for **every lawful instance** (`LawfulExtMem`, `ExtCC/Laws.lean`):
  `contents s` is the list of records a stream holds, and `result x` is the value a run
  of `x` returns. `(result (cc E)).1` is `cc E`'s output stream; `.1` drops the size fact
  that comes with it.
* The I/O bounds are about the proof model `ModelStream P C` (`ExtCC/Stream.lean`): `.time`
  is the cost a run adds up, each operation charging its entry in the cost table `C`. They
  assume `WithinBudget P C` (`ExtCC/Cost.lean`): every entry of `C` is at most its budget
  on machine `P`. No result here covers the simulated device.
-/

namespace ExtCC

open MonadResult LawfulExtMem

/-! ## Definitions the statements use -/

/-- r(x) in the paper's RL(F, I): the parent of `x` in `F`, or `x` itself if `x` is not a
child in `F`. For `cc`'s output, `parentOr F x` is the root of `x`'s star. -/
example (F : List (Nat × Nat)) (x : Nat) :
    parentOr F x = match F.find? (fun a => a.2 == x) with
      | some (p, _) => p
      | none => x :=
  rfl

/-- A forest of rooted stars, as (parent, child) arcs: every vertex is a child at most
once, and no parent is also a child. -/
example (F : List (Nat × Nat)) :
    IsStarForest F ↔ (F.map Prod.snd).Nodup ∧ ∀ a ∈ F, a.1 ∉ F.map Prod.snd :=
  Iff.rfl

/-- The vertices of an edge list: both endpoints of every edge, with repetitions. -/
example (E : List (Nat × Nat)) : endpoints E = E.flatMap fun e => [e.1, e.2] :=
  rfl

/-- `Reach E u v`: v is reachable from u along edges of `E`, in either direction, in zero
or more steps. -/
example (E : List (Nat × Nat)) (u v : Nat) :
    Reach E u v ↔ Relation.ReflTransGen (fun a b => (a, b) ∈ E ∨ (b, a) ∈ E) u v :=
  Iff.rfl

/-! ## `cc`'s type: termination and the size of the output

`cc` returns a stream of at most 2|E| arcs, with a proof of that bound. Lean accepts the
definition only after checking that the recursion terminates. -/

example {m S} [Monad m] [ExtMem m S] (E : S (Nat × Nat)) :
    m {F : S (Nat × Nat) // ExtMem.length F ≤ 2 * ExtMem.length E} :=
  cc E

/-! ## Correctness, for every lawful instance -/

section Correctness

variable {m : Type → Type} {S : Type → Type} [Monad m] [LawfulMonad m] [MonadResult m]
  [ExtMem m S] [LawfulExtMem m S]

/-! ### The laws

What "lawful" means: one law per operation, saying what `contents` of its output is, as a
`List` function of its inputs' `contents`. Besides these, the correctness theorems assume
only that `m` is a lawful monad and that `result` commutes with `pure` and `>>=`
(`MonadResult`). -/

/-- `length` is the number of records. -/
example {α : Type} (s : S α) : ExtMem.length s = (contents s).length :=
  length_eq s

/-- The sort law: `sortBy key` is a stable sort by `key` (Lean's `List.mergeSort` is
stable). -/
example {α : Type} (key : α → Nat) (s : S α) :
    contents (result (ExtMem.sortBy key s)).1 =
      (contents s).mergeSort (fun a b => decide (key a ≤ key b)) :=
  contents_sortBy key s

/-- The merge-join law (first match): each record `a` of `as` is combined by `f` with the
first record of `bs` whose key equals `a`'s, or with `none` if there is none. Both inputs
must come from `sortBy` on the join keys (`isSortedBy`). -/
example {α β γ : Type} (keyA : α → Nat) (keyB : β → Nat) (f : α → Option β → γ) (as : S α)
    (bs : S β) (ha : ExtMem.isSortedBy keyA as) (hb : ExtMem.isSortedBy keyB bs) :
    contents (result (ExtMem.mergeJoin keyA keyB f as bs ha hb)).1 =
      (contents as).map fun a => f a ((contents bs).find? fun b => keyB b == keyA a) :=
  contents_mergeJoin keyA keyB f as bs ha hb

/-- `filterMap f` is `List.filterMap f`. -/
example {α β : Type} (f : α → Option β) (s : S α) :
    contents (result (ExtMem.filterMap f s)).1 = (contents s).filterMap f :=
  contents_filterMap f s

/-- `split` gives the first ⌊n/2⌋ records and the rest. -/
example {α : Type} (s : S α) :
    contents (result (ExtMem.split s)).1.1 = (contents s).take ((contents s).length / 2) ∧
      contents (result (ExtMem.split s)).1.2 = (contents s).drop ((contents s).length / 2) :=
  ⟨contents_split_fst s, contents_split_snd s⟩

/-- `append` is `++`. -/
example {α : Type} (s t : S α) :
    contents (result (ExtMem.append s t)).1 = contents s ++ contents t :=
  contents_append s t

/-- `load` reads the records into memory, and `store` writes a list out as a stream. -/
example {α : Type} (s : S α) (h : ExtMem.length s ≤ ExtMem.memSize S) (l : List α) :
    (result (ExtMem.load s h)).1 = contents s ∧
      contents (result (ExtMem.store (S := S) l)).1 = l :=
  ⟨result_load s h, contents_store l⟩

/-! ### The theorems -/

/-- Relabeling (Section 3.2, Lemma 3.4's algorithm) computes RL(F, I): every edge of `I`
with both endpoints replaced by their parents in `F`, up to order. -/
example (F I : S (Nat × Nat)) :
    (contents (result (relabel F I)).1).Perm
      ((contents I).map fun e => (parentOr (contents F) e.1, parentOr (contents F) e.2)) :=
  relabel_perm F I

/-- Contraction (Lemma 3.5's algorithm): the edges of `E` relabeled by `F`, with the
loops dropped, up to order. -/
example (F E : S (Nat × Nat)) :
    (contents (result (contract F E)).1).Perm
      (((contents E).map fun e => (parentOr (contents F) e.1, parentOr (contents F) e.2)).filter
        fun e => e.1 != e.2) :=
  contract_perm F E

/-- **Algorithm CC is correct**: `cc`'s output is a star forest whose vertices are vertices
of the input, and two vertices have the same root in it exactly when they are connected in
the input. So `cc` computes the connected components. -/
example (E : S (Nat × Nat)) :
    IsStarForest (contents (result (cc E)).1) ∧
      endpoints (contents (result (cc E)).1) ⊆ endpoints (contents E) ∧
      ∀ u v, parentOr (contents (result (cc E)).1) u =
        parentOr (contents (result (cc E)).1) v ↔ Reach (contents E) u v :=
  cc_correct E

end Correctness

/-! ## I/O bounds, on the proof model

The budgets on machine `P` (`ExtCC/Cost.lean`) are built from scan(n) and sort(n), below. -/

section IO

variable {P : Machine} {C : Costs}

/-- Reading or writing `n` records: scan(n) = ⌈n/B⌉ block transfers (`⌈/⌉` is division
rounded up). -/
example (P : Machine) (n : Nat) : P.scan n = n ⌈/⌉ P.B :=
  rfl

/-- Sorting `n` records: sort(n) = c·⌈n/B⌉·(1 + ⌈log_k ⌈n/M⌉⌉), run formation plus one
pass per level of k-way merging. -/
example (P : Machine) (n : Nat) : P.sort n = P.c * P.scan n * (1 + Nat.clog P.k (n ⌈/⌉ P.M)) :=
  rfl

/-- Each operation's budget, on the lengths of the streams it reads and writes (inputs
first): a sort of the input for `sortBy`, and for every other operation a scan of each
stream it reads and each it writes. -/
example (P : Machine) :
    budget P =
      { sortBy := fun i _ => P.sort i
        filterMap := fun i o => P.scan i + P.scan o
        split := fun i o₁ o₂ => P.scan i + P.scan o₁ + P.scan o₂
        append := fun i₁ i₂ o => P.scan i₁ + P.scan i₂ + P.scan o
        mergeJoin := fun a b o => P.scan a + P.scan b + P.scan o
        load := fun i => P.scan i
        store := fun o => P.scan o } :=
  rfl

/-- The proof model run at budget (costs equal to the budgets, `C = budget P`) satisfies
the hypothesis, so the bounds below apply to it. -/
example (P : Machine) : WithinBudget P (budget P) :=
  budget_within P

/-- Relabeling (Lemma 3.4): time ≤ sort(|F|) + 2·sort(|I|) + 2·(2·scan(|I|) + scan(|F|)). -/
example (hC : WithinBudget P C) (F I : ModelStream P C (Nat × Nat)) :
    (relabel F I).time ≤
      P.sort (ExtMem.length F) + 2 * P.sort (ExtMem.length I) +
        2 * (2 * P.scan (ExtMem.length I) + P.scan (ExtMem.length F)) :=
  time_relabel_le hC F I

/-- Contraction (Lemma 3.5): relabeling's bound with I = E, plus 2·scan(|E|). -/
example (hC : WithinBudget P C) (F E : ModelStream P C (Nat × Nat)) :
    (contract F E).time ≤
      P.sort (ExtMem.length F) + 2 * P.sort (ExtMem.length E) +
        2 * (2 * P.scan (ExtMem.length E) + P.scan (ExtMem.length F)) +
        2 * P.scan (ExtMem.length E) :=
  time_contract_le hC F E

/-- The recurrence T(n) = `ccBound P n` (Lemma 4.1). While the input fits in memory, T is
the base case's cost. -/
example (P : Machine) {n : Nat} (h : n ≤ P.M) : ccBound P n = baseCost P n :=
  ccBound_of_le P h

/-- Otherwise T is two subproblems of ⌈n/2⌉ edges (`n - n / 2`) plus one step's cost, the
exact sum of the step's operations' budgets. -/
example (P : Machine) {n : Nat} (h : P.M < n) :
    ccBound P n = 2 * ccBound P (n - n / 2) + stepCost P n :=
  ccBound_of_lt P h

/-- `cc` costs at most T(|E|). -/
example (hC : WithinBudget P C) (E : ModelStream P C (Nat × Nat)) :
    (cc E).time ≤ ccBound P (ExtMem.length E) :=
  time_cc_le hC E

/-- **The I/O bound for Algorithm CC** (Lemma 4.1 with explicit constants):
(cc E).time ≤ (200 + 64·⌈log₂ ⌈|E|/M⌉⌉)·sort(|E|). -/
example (hC : WithinBudget P C) (E : ModelStream P C (Nat × Nat)) :
    (cc E).time ≤
      (200 + 64 * Nat.clog 2 (ExtMem.length E ⌈/⌉ P.M)) * P.sort (ExtMem.length E) :=
  time_cc_le_affine hC E

end IO

end ExtCC
