module

public import ExtCC.CC
public import ExtCC.Proofs.BaseCase
public import ExtCC.Proofs.NoStarLeaf

/-!
# The star-forest theorem for Algorithm CC

The invariant proved of a forest F computed from an edge list E is

  `IsStarForest F ∧ endpoints F ⊆ endpoints E`

(a star forest, with no vertex that is not a vertex of E). The second part is needed for
the induction, not only as a property of the output: step 5's argument uses that the
vertices of CC(G′) are vertices of G′.

This file proves that step 5 of Algorithm CC (Section 3) preserves the invariant: if
F₁ = CC(G₁) satisfies it for E₁ and F′ = CC(G′) satisfies it for G′ = `contract F₁ E₂`,
then F′ ∪ RL(F′, F₁) satisfies it for E₁ ++ E₂ (`step_inv` on lists, `step_inv_stream`
for any lawful instance). With the base case (`baseForest_inv`, `contents_baseCase`), strong
induction on |E| gives the theorem for `cc` (`cc_starForest`).

Why step 5 gives a star forest (the argument of Lemma 3.2, with r′ = `parentOr F′`):
* No leaf v of F₁ is a vertex of G′ (`child_not_mem_endpoints_contract`), so v is not a
  vertex of F′ either. Hence r′ v = v: relabeling keeps the children of F₁, and they are
  disjoint from the children of F′ (vertices of G′).
* A relabeled parent r′ p is never a child of F′ (F′ is a star forest), and never a leaf
  of F₁: it is either p itself (a parent of F₁, so not a child of F₁), or a vertex of F′,
  hence of G′, which contains no leaf of F₁.
* A parent of F′ is a vertex of G′, so not a leaf of F₁ either.
-/

public section

namespace ExtCC

open MonadResult LawfulExtMem

/-! ## Step 5 preserves the invariant -/

/-- **Step 5 preserves the invariant**, on lists. F₁ is a star forest on the vertices of
E₁; every vertex of G is `parentOr F₁ x` for a vertex x of E₂ (what contraction gives,
`mem_endpoints_contract`); F′ is a star forest on the vertices of G. Then
F′ ++ RL(F′, F₁) is a star forest on the vertices of E₁ ++ E₂. -/
theorem step_inv {E₁ E₂ F₁ G F' : List (Nat × Nat)}
    (h₁ : IsStarForest F₁) (h₁e : endpoints F₁ ⊆ endpoints E₁)
    (hG : ∀ w ∈ endpoints G, ∃ x ∈ endpoints E₂, w = parentOr F₁ x)
    (h' : IsStarForest F') (h'e : endpoints F' ⊆ endpoints G) :
    IsStarForest (F' ++ F₁.map fun e => (parentOr F' e.1, parentOr F' e.2)) ∧
      endpoints (F' ++ F₁.map fun e => (parentOr F' e.1, parentOr F' e.2)) ⊆
        endpoints (E₁ ++ E₂) := by
  -- No leaf of F₁ is a vertex of G (the no-star-leaf lemma, on lists), nor of F′.
  have hleafG : ∀ v ∈ F₁.map Prod.snd, v ∉ endpoints G := by
    intro v hv hvG
    obtain ⟨x, -, rfl⟩ := hG v hvG
    exact h₁.parentOr_not_mem x hv
  have hleafF' : ∀ v ∈ F₁.map Prod.snd, v ∉ endpoints F' := fun v hv h => hleafG v hv (h'e h)
  -- So relabeling by F′ keeps every leaf of F₁, and the children of RL(F′, F₁) are F₁'s.
  have hfix : ∀ e ∈ F₁, parentOr F' e.2 = e.2 := fun e he =>
    parentOr_of_not_mem fun hc =>
      hleafF' e.2 (List.mem_map_of_mem he) (mem_endpoints_of_mem_map_snd hc)
  have hchildren : (F₁.map fun e => (parentOr F' e.1, parentOr F' e.2)).map Prod.snd =
      F₁.map Prod.snd := by
    rw [List.map_map]
    exact List.map_congr_left fun e he => hfix e he
  -- Vertices of G are vertices of E₁ ++ E₂: r₁ x is x (in E₂) or a vertex of F₁ (in E₁).
  have hGE : ∀ w ∈ endpoints G, w ∈ endpoints (E₁ ++ E₂) := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := hG w hw
    rw [mem_endpoints_append]
    rcases parentOr_eq_or_mem F₁ x with h | h
    · rw [h]
      exact Or.inr hx
    · exact Or.inl (h₁e h)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · -- Children: F′'s (vertices of G) and F₁'s (not vertices of G) are disjoint.
    rw [List.map_append, hchildren]
    refine List.nodup_append.mpr ⟨h'.1, h₁.1, ?_⟩
    rintro a ha b hb rfl
    exact hleafF' a hb (mem_endpoints_of_mem_map_snd ha)
  · -- Parents are not children.
    intro a ha
    rw [List.map_append, hchildren, List.mem_append, not_or]
    rcases List.mem_append.mp ha with ha | ha
    · -- A parent of F′: not a child of F′, and a vertex of G, so not a leaf of F₁.
      exact ⟨h'.2 a ha, fun hc => hleafF' a.1 hc (fst_mem_endpoints ha)⟩
    · -- A relabeled parent r′ p of F₁: never a child of F′; and p or a vertex of F′.
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
      refine ⟨h'.parentOr_not_mem e.1, fun hc => ?_⟩
      rcases parentOr_eq_or_mem F' e.1 with h | h
      · rw [h] at hc
        exact h₁.2 e he hc
      · exact hleafF' _ hc h
  · -- Vertices: those of F′ are in G; those of RL(F′, F₁) are r′ y for y a vertex of F₁.
    intro w hw
    rcases mem_endpoints_append.mp hw with hw | hw
    · exact hGE w (h'e hw)
    · have key : ∀ y ∈ endpoints F₁, parentOr F' y ∈ endpoints (E₁ ++ E₂) := by
        intro y hy
        rcases parentOr_eq_or_mem F' y with h | h
        · rw [h, mem_endpoints_append]
          exact Or.inl (h₁e hy)
        · exact hGE _ (h'e h)
      obtain ⟨a, ha, hwa⟩ := mem_endpoints.mp hw
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
      rcases hwa with rfl | rfl
      · exact key _ (fst_mem_endpoints he)
      · exact key _ (snd_mem_endpoints he)

/-- **Step 5 preserves the invariant**, for any lawful instance: if F₁ is a star forest on
the vertices of E₁, and F′ a star forest on the vertices of G′ = `contract F₁ E₂`, then
`append F′ (relabel F′ F₁)` (step 5 of `cc`) is a star forest on the vertices of
E₁ ++ E₂. -/
theorem step_inv_stream {m S} [Monad m] [LawfulMonad m] [MonadResult m] [ExtMem m S]
    [LawfulExtMem m S] (E₁ E₂ F₁ F' : S (Nat × Nat))
    (h₁ : IsStarForest (contents F₁)) (h₁e : endpoints (contents F₁) ⊆ endpoints (contents E₁))
    (h' : IsStarForest (contents F'))
    (h'e : endpoints (contents F') ⊆ endpoints (contents (result (contract F₁ E₂)).1)) :
    IsStarForest (contents (result (ExtMem.append F' (result (relabel F' F₁)).1)).1) ∧
      endpoints (contents (result (ExtMem.append F' (result (relabel F' F₁)).1)).1) ⊆
        endpoints (contents E₁ ++ contents E₂) := by
  obtain ⟨hs, he⟩ := step_inv h₁ h₁e (fun w hw => mem_endpoints_contract F₁ E₂ hw) h' h'e
  have hp : (contents (result (ExtMem.append F' (result (relabel F' F₁)).1)).1).Perm
      (contents F' ++ (contents F₁).map fun e =>
        (parentOr (contents F') e.1, parentOr (contents F') e.2)) := by
    rw [contents_append]
    exact (relabel_perm F' F₁).append_left _
  exact ⟨hs.perm hp.symm, fun w hw => he ((mem_endpoints_of_perm hp).mp hw)⟩

/-! ## The theorem -/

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

/-- **The star-forest theorem** (Section 3; Lemma 3.2's claim that CC(G) is a forest of
rooted stars): for any lawful instance, `cc E` is a star forest whose vertices are
vertices of E. Strong induction on |E|: the base case is `baseForest_inv`; a recursive
step is `step_inv_stream`, applied to the two recursive calls (on E₁ and on G′, both
shorter than E), and E₁ ++ E₂ = E by the split laws. -/
theorem cc_starForest {m S} [Monad m] [LawfulMonad m] [MonadResult m] [ExtMem m S]
    [LawfulExtMem m S] (E : S (Nat × Nat)) :
    IsStarForest (contents (result (cc E)).1) ∧
      endpoints (contents (result (cc E)).1) ⊆ endpoints (contents E) := by
  suffices h : ∀ n (E : S (Nat × Nat)), ExtMem.length E = n →
      IsStarForest (contents (result (cc E)).1) ∧
        endpoints (contents (result (cc E)).1) ⊆ endpoints (contents E) from h _ E rfl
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
      exact baseForest_inv _
    · -- Recursive step: both recursive calls are on shorter streams.
      have hE₁ : ExtMem.length (result (ExtMem.split E)).1.1 = n / 2 :=
        hE ▸ (result (ExtMem.split E)).2.1
      have hE₂ : ExtMem.length (result (ExtMem.split E)).1.2 = n - n / 2 :=
        hE ▸ (result (ExtMem.split E)).2.2
      have hG' : ExtMem.length (result (contract (result (cc (result (ExtMem.split E)).1.1)).1
          (result (ExtMem.split E)).1.2)).1 ≤ ExtMem.length (result (ExtMem.split E)).1.2 :=
        (result (contract _ _)).2
      obtain ⟨i₁, i₁e⟩ := ih _ (by omega) _ hE₁
      obtain ⟨i₂, i₂e⟩ := ih _ (by omega) (result (contract
        (result (cc (result (ExtMem.split E)).1.1)).1 (result (ExtMem.split E)).1.2)).1 rfl
      have hsplit : contents (result (ExtMem.split E)).1.1 ++
          contents (result (ExtMem.split E)).1.2 = contents E := by
        simp only [contents_split_fst, contents_split_snd, List.take_append_drop]
      rw [contents_cc_step E hn, ← hsplit]
      exact step_inv_stream _ _ _ _ i₁ i₁e i₂ i₂e

end ExtCC
