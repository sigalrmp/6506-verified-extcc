module

public import ExtCC.CC
public import ExtCC.Proofs.BaseCase
public import ExtCC.Proofs.CCStep

/-!
# Algorithm CC is correct

**`cc_correct`** (Section 3; Lemmas 3.1 and 3.2): for any lawful instance, the output F of
`cc E` is a star forest whose vertices are vertices of E, and two vertices have the same
root in F exactly when they are connected in E. So `cc` computes the connected components.

One strong induction on |E| (`cc_inv`) proves four properties of F, with r = `parentOr F`:
* F is a star forest;
* its vertices are vertices of E (needed by the induction, not only as a property of the
  output: step 5's argument uses that the vertices of CC(G′) are vertices of G′);
* (S) every vertex reaches its root: `Reach E x (r x)`;
* (C) the ends of every edge have the same root: `r e.1 = r e.2` for `e ∈ E`.

The base case is `ExtCC/Proofs/BaseCase.lean`. In a recursive step both recursive calls,
on E₁ and on G′ = `contract F₁ E₂`, are on shorter inputs, `ExtCC/Proofs/CCStep.lean`
shows that step 5 preserves the four properties, and E₁ ++ E₂ = E by the split laws.

(S) and (C) give same root ↔ connected (`root_eq_iff_reach`): (C) makes roots constant
along paths, and by (S), u ⇝ r u = r v ⇜ v. The parts are also stated separately:
`cc_starForest`, `cc_components`, and its two directions.
-/

public section

namespace ExtCC

open MonadResult LawfulExtMem

/-- One recursive step of `cc` (|E| > M), on contents: the output is step 5 applied to the
streams `cc` computes. -/
theorem contents_cc_step {m S} [Monad m] [LawfulMonad m] [MonadResult m] [ExtMem m S]
    [LawfulExtMem m S] (E : S (Nat × Nat)) (h : ¬ ExtMem.length E ≤ ExtMem.memSize S) :
    let E₁ := (result (ExtMem.split E)).1.1
    let E₂ := (result (ExtMem.split E)).1.2
    let F₁ := (result (cc E₁)).1
    let F' := (result (cc (result (contract F₁ E₂)).1)).1
    contents (result (cc E)).1 =
      contents (result (ExtMem.append F' (result (relabel F' F₁)).1)).1 := by
  intro E₁ E₂ F₁ F'
  rw [cc]
  simp only [h, ↓reduceDIte, result_bind, result_pure]
  rfl

/-! ## The induction -/

/-- **The invariant of `cc`**: for any lawful instance, `cc E`'s output is a star forest
on vertices of E, every vertex reaches its root in E (S), and the ends of every edge of E
have the same root (C). Strong induction on |E|: the base case is `baseForest_inv`,
`reach_parentOr_baseForest` and `parentOr_baseForest_edge`; a recursive step applies the
induction hypothesis to the calls on E₁ and on G′ (both shorter than E), then
`step_inv_stream` for the star forest, and `parentOr_step_stream` (the output's root
function is r′ ∘ r₁) with `reach_step` and `edge_step` for (S) and (C). -/
theorem cc_inv {m S} [Monad m] [LawfulMonad m] [MonadResult m] [ExtMem m S]
    [LawfulExtMem m S] (E : S (Nat × Nat)) :
    IsStarForest (contents (result (cc E)).1) ∧
      endpoints (contents (result (cc E)).1) ⊆ endpoints (contents E) ∧
      (∀ x, Reach (contents E) x (parentOr (contents (result (cc E)).1) x)) ∧
      ∀ e ∈ contents E, parentOr (contents (result (cc E)).1) e.1 =
        parentOr (contents (result (cc E)).1) e.2 := by
  suffices h : ∀ n (E : S (Nat × Nat)), ExtMem.length E = n →
      IsStarForest (contents (result (cc E)).1) ∧
        endpoints (contents (result (cc E)).1) ⊆ endpoints (contents E) ∧
        (∀ x, Reach (contents E) x (parentOr (contents (result (cc E)).1) x)) ∧
        ∀ e ∈ contents E, parentOr (contents (result (cc E)).1) e.1 =
          parentOr (contents (result (cc E)).1) e.2 from h _ E rfl
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro E hE
    have hM := ExtMem.memSize_pos (S := S)
    by_cases hn : ExtMem.length E ≤ ExtMem.memSize S
    · -- Base case: `cc E` is `baseCase E`, whose output is `baseForest (contents E)`.
      have hcc : contents (result (cc E)).1 = baseForest (contents E) := by
        rw [cc]
        simp only [hn, ↓reduceDIte]
        exact contents_baseCase E hn
      rw [hcc]
      exact ⟨(baseForest_inv _).1, (baseForest_inv _).2, reach_parentOr_baseForest _,
        fun e he => parentOr_baseForest_edge he⟩
    · -- Recursive step: both recursive calls are on shorter streams.
      have hE₁ : ExtMem.length (result (ExtMem.split E)).1.1 = n / 2 :=
        hE ▸ (result (ExtMem.split E)).2.1
      have hE₂ : ExtMem.length (result (ExtMem.split E)).1.2 = n - n / 2 :=
        hE ▸ (result (ExtMem.split E)).2.2
      have hG' : ExtMem.length (result (contract (result (cc (result (ExtMem.split E)).1.1)).1
          (result (ExtMem.split E)).1.2)).1 ≤ ExtMem.length (result (ExtMem.split E)).1.2 :=
        (result (contract _ _)).2
      obtain ⟨s₁, e₁, r₁, c₁⟩ := ih _ (by omega) _ hE₁
      obtain ⟨s', e', r', c'⟩ := ih _ (by omega) (result (contract
        (result (cc (result (ExtMem.split E)).1.1)).1 (result (ExtMem.split E)).1.2)).1 rfl
      have hsplit : contents (result (ExtMem.split E)).1.1 ++
          contents (result (ExtMem.split E)).1.2 = contents E := by
        simp only [contents_split_fst, contents_split_snd, List.take_append_drop]
      rw [contents_cc_step E hn, ← hsplit]
      obtain ⟨s, e⟩ := step_inv_stream _ _ _ _ s₁ e₁ s' e'
      simp only [parentOr_step_stream _ _ _ s₁ s' e']
      exact ⟨s, e, reach_step r₁ (contract_perm _ _) r', edge_step c₁ (contract_perm _ _) c'⟩

/-! ## The theorems -/

/-- **The star-forest theorem** (Section 3; Lemma 3.2's claim that CC(G) is a forest of
rooted stars): for any lawful instance, `cc E` is a star forest whose vertices are
vertices of E. -/
theorem cc_starForest {m S} [Monad m] [LawfulMonad m] [MonadResult m] [ExtMem m S]
    [LawfulExtMem m S] (E : S (Nat × Nat)) :
    IsStarForest (contents (result (cc E)).1) ∧
      endpoints (contents (result (cc E)).1) ⊆ endpoints (contents E) :=
  ⟨(cc_inv E).1, (cc_inv E).2.1⟩

/-- **(S) for `cc`**: for any lawful instance, every vertex reaches its root in `cc E`'s
output along edges of E. -/
theorem cc_reach_root {m S} [Monad m] [LawfulMonad m] [MonadResult m] [ExtMem m S]
    [LawfulExtMem m S] (E : S (Nat × Nat)) (x : Nat) :
    Reach (contents E) x (parentOr (contents (result (cc E)).1) x) :=
  (cc_inv E).2.2.1 x

/-- **(C) for `cc`**: for any lawful instance, the two ends of every edge of E have the
same root in `cc E`'s output. -/
theorem cc_edge_root {m S} [Monad m] [LawfulMonad m] [MonadResult m] [ExtMem m S]
    [LawfulExtMem m S] (E : S (Nat × Nat)) :
    ∀ e ∈ contents E, parentOr (contents (result (cc E)).1) e.1 =
      parentOr (contents (result (cc E)).1) e.2 :=
  (cc_inv E).2.2.2

/-- **Connected vertices get the same root**: for any lawful instance, if v is reachable
from u in E then u and v have the same root in `cc E`'s output. From (C), since roots
are then constant along paths (`label_eq_of_reach`). -/
theorem cc_root_eq_of_reach {m S} [Monad m] [LawfulMonad m] [MonadResult m] [ExtMem m S]
    [LawfulExtMem m S] (E : S (Nat × Nat)) {u v : Nat} (h : Reach (contents E) u v) :
    parentOr (contents (result (cc E)).1) u = parentOr (contents (result (cc E)).1) v :=
  label_eq_of_reach (cc_edge_root E) h

/-- **Vertices with the same root are connected**: for any lawful instance, if u and v
have the same root in `cc E`'s output, then v is reachable from u in E. -/
theorem cc_reach_of_root_eq {m S} [Monad m] [LawfulMonad m] [MonadResult m] [ExtMem m S]
    [LawfulExtMem m S] (E : S (Nat × Nat)) {u v : Nat}
    (h : parentOr (contents (result (cc E)).1) u = parentOr (contents (result (cc E)).1) v) :
    Reach (contents E) u v :=
  (root_eq_iff_reach (cc_reach_root E) (cc_edge_root E) u v).mp h

/-- **Algorithm CC computes the connected components** (Section 3; Lemmas 3.1 and 3.2):
for any lawful instance and all vertices u, v, u and v have the same root in `cc E`'s
output exactly when v is reachable from u along edges of E. With `cc_starForest` (the
output is a star forest on the vertices of E), the stars of `cc E` are the connected
components of E. -/
theorem cc_components {m S} [Monad m] [LawfulMonad m] [MonadResult m] [ExtMem m S]
    [LawfulExtMem m S] (E : S (Nat × Nat)) (u v : Nat) :
    parentOr (contents (result (cc E)).1) u = parentOr (contents (result (cc E)).1) v ↔
      Reach (contents E) u v :=
  root_eq_iff_reach (cc_reach_root E) (cc_edge_root E) u v

/-- **Algorithm CC is correct** (Section 3; Lemmas 3.1 and 3.2): for any lawful instance,
`cc E`'s output is a star forest whose vertices are vertices of E, and two vertices have
the same root in it exactly when they are connected in E. -/
theorem cc_correct {m S} [Monad m] [LawfulMonad m] [MonadResult m] [ExtMem m S]
    [LawfulExtMem m S] (E : S (Nat × Nat)) :
    IsStarForest (contents (result (cc E)).1) ∧
      endpoints (contents (result (cc E)).1) ⊆ endpoints (contents E) ∧
      ∀ u v, parentOr (contents (result (cc E)).1) u =
        parentOr (contents (result (cc E)).1) v ↔ Reach (contents E) u v :=
  ⟨(cc_inv E).1, (cc_inv E).2.1, cc_components E⟩

end ExtCC
