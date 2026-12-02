module

public import ExtCC.Proofs.NoStarLeaf

/-!
# One recursive step of Algorithm CC

Step 5 of Algorithm CC (Section 3) combines F₁ = CC(G₁) and F′ = CC(G′), where
G′ = `contract F₁ E₂`, into F′ ∪ RL(F′, F₁). This file proves that the step preserves each
property that the induction in `ExtCC/Proofs/CC.lean` carries, given that both recursive
calls have it. With r₁ = `parentOr F₁` and r′ = `parentOr F′`:

* **Star forest** on the vertices of the input (`step_inv` on lists, `step_inv_stream` for
  any lawful instance): Lemma 3.2's argument, below.
* **The root function** of the output is r′ ∘ r₁ (`parentOr_step`, `parentOr_step_stream`).
* **Lemma 3.1**, through r′ ∘ r₁: (C) the ends of every edge have the same root, since an
  edge of E₂ becomes an edge (r₁ a, r₁ b) of G′ or a loop (`edge_step`); (S) every vertex
  reaches its root, since an edge of G′ comes from an edge (c, d) of E₂ and
  r₁ c ⇜ c – d ⇝ r₁ d is a path in E (`reach_step`).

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

/-! ## Star forest -/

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

/-! ## The root function -/

/-- **The root function of step 5's output is r′ ∘ r₁**, on lists, under the hypotheses of
`step_inv` (F₁ a star forest, every vertex of G is r₁ x for a vertex x of E₂, F′ a star
forest on the vertices of G). Three cases for x:
* x is a leaf of F₁, with arc (p, x): x is not a vertex of G (no-star-leaf), so r′ x = x,
  and the output has the arc (r′ p, x);
* x is a child of F′: its arc is in the output, and x, a vertex of G, is not a leaf of
  F₁, so r₁ x = x;
* otherwise x is a child of neither, so every root function involved fixes it.

The lookups use that the output is a star forest (`step_inv`). -/
theorem parentOr_step {E₂ F₁ G F' : List (Nat × Nat)} (h₁ : IsStarForest F₁)
    (hG : ∀ w ∈ endpoints G, ∃ x ∈ endpoints E₂, w = parentOr F₁ x)
    (h' : IsStarForest F') (h'e : endpoints F' ⊆ endpoints G) (x : Nat) :
    parentOr (F' ++ F₁.map fun e => (parentOr F' e.1, parentOr F' e.2)) x =
      parentOr F' (parentOr F₁ x) := by
  have hout := (step_inv (E₁ := F₁) h₁ (fun _ h => h) hG h' h'e).1
  -- No leaf of F₁ is a vertex of F′ (it is not a vertex of G).
  have hleaf : ∀ v ∈ F₁.map Prod.snd, v ∉ endpoints F' := by
    intro v hv hvF
    obtain ⟨y, -, rfl⟩ := hG v (h'e hvF)
    exact h₁.parentOr_not_mem y hv
  by_cases hx₁ : x ∈ F₁.map Prod.snd
  · -- A leaf of F₁, with arc (p, x): the output has the arc (r′ p, x).
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx₁
    have hfix : parentOr F' a.2 = a.2 :=
      parentOr_of_not_mem fun h => hleaf a.2 hx₁ (mem_endpoints_of_mem_map_snd h)
    have hmem : (parentOr F' a.1, a.2) ∈
        F' ++ F₁.map fun e => (parentOr F' e.1, parentOr F' e.2) :=
      List.mem_append_right _ (List.mem_map.mpr ⟨a, ha, by rw [hfix]⟩)
    rw [hout.parentOr_eq hmem, h₁.parentOr_eq ha]
  · rw [parentOr_of_not_mem hx₁]
    by_cases hx' : x ∈ F'.map Prod.snd
    · -- A child of F′, with arc (q, x): the output has it too.
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx'
      rw [hout.parentOr_eq (List.mem_append_left _ ha), h'.parentOr_eq ha]
    · -- Neither: x is not a child of the output, whose children are F′'s and F₁'s.
      rw [parentOr_of_not_mem hx']
      apply parentOr_of_not_mem
      rw [List.map_append, List.mem_append, not_or, List.map_map]
      refine ⟨hx', fun h => ?_⟩
      obtain ⟨a, ha, hax⟩ := List.mem_map.mp h
      have hfix : parentOr F' a.2 = a.2 := parentOr_of_not_mem fun h =>
        hleaf a.2 (List.mem_map_of_mem ha) (mem_endpoints_of_mem_map_snd h)
      simp only [Function.comp_apply, hfix] at hax
      exact hx₁ (hax ▸ List.mem_map_of_mem ha)

/-- **The root function of step 5's output is r′ ∘ r₁**, for any lawful instance: with
F₁ and F′ star forests and F′ on the vertices of G′ = `contract F₁ E₂`, the root function
of `append F′ (relabel F′ F₁)` is `parentOr F′ ∘ parentOr F₁`. From `parentOr_step`, since
the output is a star forest and so its root function does not depend on the order. -/
theorem parentOr_step_stream {m S} [Monad m] [LawfulMonad m] [MonadResult m] [ExtMem m S]
    [LawfulExtMem m S] (F₁ E₂ F' : S (Nat × Nat)) (h₁ : IsStarForest (contents F₁))
    (h' : IsStarForest (contents F'))
    (h'e : endpoints (contents F') ⊆ endpoints (contents (result (contract F₁ E₂)).1)) (x : Nat) :
    parentOr (contents (result (ExtMem.append F' (result (relabel F' F₁)).1)).1) x =
      parentOr (contents F') (parentOr (contents F₁) x) := by
  have hG := fun w (hw : w ∈ endpoints (contents (result (contract F₁ E₂)).1)) =>
    mem_endpoints_contract F₁ E₂ hw
  have hp : (contents F' ++ (contents F₁).map fun e =>
      (parentOr (contents F') e.1, parentOr (contents F') e.2)).Perm
      (contents (result (ExtMem.append F' (result (relabel F' F₁)).1)).1) := by
    rw [contents_append]
    exact ((relabel_perm F' F₁).append_left _).symm
  have hout := (step_inv (E₁ := contents F₁) h₁ (fun _ h => h) hG h' h'e).1
  rw [← hout.parentOr_perm hp]
  exact parentOr_step h₁ hG h' h'e x

/-! ## Lemma 3.1: (C) and (S) -/

/-- **(C) through a recursive step** (the completeness half of Lemma 3.1: contraction
keeps connected vertices connected). If r₁ is equal on the ends of every edge of E₁, G is
E₂ relabeled by r₁ with loops dropped (up to order, as `contract_perm` gives it), and r′ is
equal on the ends of every edge of G, then r′ ∘ r₁ is equal on the ends of every edge of
E₁ ++ E₂. An edge (a, b) of E₂ either has r₁ a = r₁ b, or (r₁ a, r₁ b) is an edge of G. -/
theorem edge_step {E₁ E₂ G : List (Nat × Nat)} {r₁ r' : Nat → Nat}
    (h₁ : ∀ e ∈ E₁, r₁ e.1 = r₁ e.2)
    (hG : G.Perm ((E₂.map fun e => (r₁ e.1, r₁ e.2)).filter fun e => e.1 != e.2))
    (h' : ∀ e ∈ G, r' e.1 = r' e.2) :
    ∀ e ∈ E₁ ++ E₂, r' (r₁ e.1) = r' (r₁ e.2) := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · rw [h₁ e he]
  · by_cases hloop : r₁ e.1 = r₁ e.2
    · rw [hloop]
    · have hmem : (r₁ e.1, r₁ e.2) ∈ G := hG.mem_iff.mpr
        (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨e, he, rfl⟩, by simpa using hloop⟩)
      exact h' _ hmem

/-- **(S) through a recursive step** (the soundness half of Lemma 3.1: contraction joins
only connected vertices). If every vertex reaches its r₁-label in E₁, G is E₂ relabeled
by r₁ with loops dropped (up to order), and every vertex reaches its r′-label in G, then
every x reaches r′ (r₁ x) in E₁ ++ E₂: x ⇝ r₁ x in E₁, then the path r₁ x ⇝ r′ (r₁ x)
in G lifts to E₁ ++ E₂, since each edge (r₁ c, r₁ d) of G comes from an edge (c, d) of E₂
and r₁ c ⇜ c – d ⇝ r₁ d. -/
theorem reach_step {E₁ E₂ G : List (Nat × Nat)} {r₁ r' : Nat → Nat}
    (h₁ : ∀ x, Reach E₁ x (r₁ x))
    (hG : G.Perm ((E₂.map fun e => (r₁ e.1, r₁ e.2)).filter fun e => e.1 != e.2))
    (h' : ∀ y, Reach G y (r' y)) (x : Nat) :
    Reach (E₁ ++ E₂) x (r' (r₁ x)) := by
  have h₁E : ∀ y, Reach (E₁ ++ E₂) y (r₁ y) := fun y =>
    (h₁ y).mono fun _ he => List.mem_append_left _ he
  -- An edge of G is (r₁ c, r₁ d) for an edge (c, d) of E₂: r₁ c ⇜ c – d ⇝ r₁ d.
  have hedge : ∀ g ∈ G, Reach (E₁ ++ E₂) g.1 g.2 := by
    intro g hg
    obtain ⟨hg', -⟩ := List.mem_filter.mp (hG.mem_iff.mp hg)
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hg'
    exact (h₁E d.1).symm.trans
      (((reach_of_mem (List.mem_append_right E₁ hd)).1).trans (h₁E d.2))
  have hlift : ∀ a b, Adj G a b → Reach (E₁ ++ E₂) a b := by
    rintro a b (hab | hba)
    · exact hedge _ hab
    · exact (hedge _ hba).symm
  exact (h₁E x).trans ((h' (r₁ x)).lift hlift)

end ExtCC
