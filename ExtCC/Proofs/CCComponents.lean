module

public import ExtCC.Proofs.CCStarForest

/-!
# Algorithm CC computes the connected components

With F the output of `cc E` and r = `parentOr F` its root function, the target is

  r u = r v ↔ `Reach E` u v   (for all u, v).

It follows from two invariants of r with respect to E:
* (S) every vertex reaches its root: `Reach E x (r x)`;
* (C) the two ends of every edge have the same root: `r e.1 = r e.2` for `e ∈ E`.

(C) gives Reach → same root, since roots are then constant along paths
(`label_eq_of_reach`); (S) gives the converse, through u ⇝ r u = r v ⇜ v.

Each invariant is proved by strong induction on |E|, as for `cc_starForest`, from:
* the base case: on its vertices, `parentOr (baseForest E)` is the fixpoint labels
  (`parentOr_baseForest`), so (S) and (C) come from `reach_label_final` and
  `label_eq_of_stable`;
* a recursive step: the root function of step 5's output F′ ∪ RL(F′, F₁) is r′ ∘ r₁, with
  r₁ = `parentOr F₁` and r′ = `parentOr F′` (`parentOr_step`, `parentOr_step_stream`);
  then contraction preserves the invariants (Lemma 3.1): for (C), an edge of E₂ becomes an
  edge (r₁ a, r₁ b) of G′ or a loop (`edge_step`); for (S), an edge of G′ comes from an
  edge (c, d) of E₂, and r₁ c ⇜ c – d ⇝ r₁ d is a path in E (`reach_step`).

With `cc_starForest`, `cc_components` says that `cc` computes the connected components.
-/

public section

namespace ExtCC

open MonadResult LawfulExtMem

/-- On a star forest, the root function does not depend on the order of the arcs (each
child has one arc). `relabel_perm` and `contract_perm` describe outputs up to order, so
this is how the root function of a stream's contents is computed. -/
theorem IsStarForest.parentOr_perm {A B : List (Nat × Nat)} (h : IsStarForest A)
    (p : A.Perm B) : parentOr A = parentOr B := by
  funext x
  by_cases hx : x ∈ A.map Prod.snd
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    rw [h.parentOr_eq ha, (h.perm p).parentOr_eq (p.mem_iff.mp ha)]
  · rw [parentOr_of_not_mem hx, parentOr_of_not_mem (fun hB => hx ((p.map _).mem_iff.mpr hB))]

/-- **Roots are components**, for any root function r: if every vertex reaches its root
(S) and the ends of every edge have the same root (C), then two vertices have the same root
exactly when they are connected. (C) makes roots constant along paths
(`label_eq_of_reach`); by (S) and symmetry, u ⇝ r u = r v ⇜ v. -/
theorem root_eq_iff_reach {E : List (Nat × Nat)} {r : Nat → Nat}
    (hreach : ∀ x, Reach E x (r x)) (hedge : ∀ e ∈ E, r e.1 = r e.2) (u v : Nat) :
    r u = r v ↔ Reach E u v :=
  ⟨fun h => (hreach u).trans (h ▸ (hreach v).symm), label_eq_of_reach hedge⟩

/-! ## The base case -/

/-- On the vertices of E, the root function of the base case's forest is the fixpoint
labels: a vertex with r v ≠ v has the arc (r v, v), and one with r v = v is no child. -/
theorem parentOr_baseForest {E : List (Nat × Nat)} {v : Nat} (hv : v ∈ endpoints E) :
    parentOr (baseForest E) v = label (fixLabels E ∅) v := by
  by_cases hr : label (fixLabels E ∅) v = v
  · rw [hr]
    apply parentOr_of_not_mem
    rw [baseForest_eq, map_snd_filterMap_rootArc, List.mem_filter]
    simp [hr]
  · have ha : (label (fixLabels E ∅) v, v) ∈ baseForest E := by
      rw [baseForest_eq]
      exact List.mem_filterMap.mpr ⟨v, mem_vertices.mpr hv, by simp [rootArc, hr]⟩
    exact (baseForest_inv E).1.parentOr_eq ha

/-- (S) for the base case: every vertex reaches its root. On a vertex of E the root is its
label (`reach_label_final`); any other vertex is no child, so it is its own root. -/
theorem reach_parentOr_baseForest (E : List (Nat × Nat)) (x : Nat) :
    Reach E x (parentOr (baseForest E) x) := by
  by_cases hx : x ∈ endpoints E
  · rw [parentOr_baseForest hx]
    exact reach_label_final E x
  · have : x ∉ (baseForest E).map Prod.snd := fun h =>
      hx ((baseForest_inv E).2 (mem_endpoints_of_mem_map_snd h))
    rw [parentOr_of_not_mem this]
    exact Relation.ReflTransGen.refl

/-- (C) for the base case: the ends of every edge have the same root, since at the
fixpoint labels agree across every edge (`label_eq_of_stable`). -/
theorem parentOr_baseForest_edge {E : List (Nat × Nat)} {e : Nat × Nat} (he : e ∈ E) :
    parentOr (baseForest E) e.1 = parentOr (baseForest E) e.2 := by
  rw [parentOr_baseForest (fst_mem_endpoints he), parentOr_baseForest (snd_mem_endpoints he)]
  exact label_eq_of_stable (relaxAll_fixLabels E ∅) e he

/-! ## The root function of a recursive step -/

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

/-! ## Completeness: (C), the ends of every edge have the same root -/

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

/-- **(C) for `cc`**: for any lawful instance, the two ends of every edge of E have the
same root in `cc E`'s output. Strong induction on |E|, as in `cc_starForest`: the base
case is `parentOr_baseForest_edge`; in a recursive step the output's root function is
r′ ∘ r₁ (`parentOr_step_stream`, with the star-forest facts from `cc_starForest`), and
`edge_step` applies with G′ = `contract F₁ E₂` (`contract_perm`). -/
theorem cc_edge_root {m S} [Monad m] [LawfulMonad m] [MonadResult m] [ExtMem m S]
    [LawfulExtMem m S] (E : S (Nat × Nat)) :
    ∀ e ∈ contents E, parentOr (contents (result (cc E)).1) e.1 =
      parentOr (contents (result (cc E)).1) e.2 := by
  suffices h : ∀ n (E : S (Nat × Nat)), ExtMem.length E = n →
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
      exact fun e he => parentOr_baseForest_edge he
    · -- Recursive step: both recursive calls are on shorter streams.
      have hE₁ : ExtMem.length (result (ExtMem.split E)).1.1 = n / 2 :=
        hE ▸ (result (ExtMem.split E)).2.1
      have hE₂ : ExtMem.length (result (ExtMem.split E)).1.2 = n - n / 2 :=
        hE ▸ (result (ExtMem.split E)).2.2
      have hG' : ExtMem.length (result (contract (result (cc (result (ExtMem.split E)).1.1)).1
          (result (ExtMem.split E)).1.2)).1 ≤ ExtMem.length (result (ExtMem.split E)).1.2 :=
        (result (contract _ _)).2
      have c₁ := ih _ (by omega) _ hE₁
      have c' := ih _ (by omega) (result (contract
        (result (cc (result (ExtMem.split E)).1.1)).1 (result (ExtMem.split E)).1.2)).1 rfl
      obtain ⟨s₁, -⟩ := cc_starForest (result (ExtMem.split E)).1.1
      obtain ⟨s', s'e⟩ := cc_starForest (result (contract
        (result (cc (result (ExtMem.split E)).1.1)).1 (result (ExtMem.split E)).1.2)).1
      have hsplit : contents (result (ExtMem.split E)).1.1 ++
          contents (result (ExtMem.split E)).1.2 = contents E := by
        simp only [contents_split_fst, contents_split_snd, List.take_append_drop]
      rw [contents_cc_step E hn, ← hsplit]
      simp only [parentOr_step_stream _ _ _ s₁ s' s'e]
      exact edge_step c₁ (contract_perm _ _) c'

/-- **Connected vertices get the same root**: for any lawful instance, if v is reachable
from u in E then u and v have the same root in `cc E`'s output. From (C), since roots
are then constant along paths (`label_eq_of_reach`). -/
theorem cc_root_eq_of_reach {m S} [Monad m] [LawfulMonad m] [MonadResult m] [ExtMem m S]
    [LawfulExtMem m S] (E : S (Nat × Nat)) {u v : Nat} (h : Reach (contents E) u v) :
    parentOr (contents (result (cc E)).1) u = parentOr (contents (result (cc E)).1) v :=
  label_eq_of_reach (cc_edge_root E) h

/-! ## Soundness: (S), every vertex reaches its root -/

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

/-- **(S) for `cc`**: for any lawful instance, every vertex reaches its root in `cc E`'s
output along edges of E. Strong induction on |E|, as for `cc_edge_root`: the base case is
`reach_parentOr_baseForest`; in a recursive step the output's root function is r′ ∘ r₁
(`parentOr_step_stream`) and `reach_step` applies with G′ = `contract F₁ E₂`. -/
theorem cc_reach_root {m S} [Monad m] [LawfulMonad m] [MonadResult m] [ExtMem m S]
    [LawfulExtMem m S] (E : S (Nat × Nat)) (x : Nat) :
    Reach (contents E) x (parentOr (contents (result (cc E)).1) x) := by
  suffices h : ∀ n (E : S (Nat × Nat)), ExtMem.length E = n →
      ∀ x, Reach (contents E) x (parentOr (contents (result (cc E)).1) x) from h _ E rfl x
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
      exact reach_parentOr_baseForest _
    · -- Recursive step: both recursive calls are on shorter streams.
      have hE₁ : ExtMem.length (result (ExtMem.split E)).1.1 = n / 2 :=
        hE ▸ (result (ExtMem.split E)).2.1
      have hE₂ : ExtMem.length (result (ExtMem.split E)).1.2 = n - n / 2 :=
        hE ▸ (result (ExtMem.split E)).2.2
      have hG' : ExtMem.length (result (contract (result (cc (result (ExtMem.split E)).1.1)).1
          (result (ExtMem.split E)).1.2)).1 ≤ ExtMem.length (result (ExtMem.split E)).1.2 :=
        (result (contract _ _)).2
      have c₁ := ih _ (by omega) _ hE₁
      have c' := ih _ (by omega) (result (contract
        (result (cc (result (ExtMem.split E)).1.1)).1 (result (ExtMem.split E)).1.2)).1 rfl
      obtain ⟨s₁, -⟩ := cc_starForest (result (ExtMem.split E)).1.1
      obtain ⟨s', s'e⟩ := cc_starForest (result (contract
        (result (cc (result (ExtMem.split E)).1.1)).1 (result (ExtMem.split E)).1.2)).1
      have hsplit : contents (result (ExtMem.split E)).1.1 ++
          contents (result (ExtMem.split E)).1.2 = contents E := by
        simp only [contents_split_fst, contents_split_snd, List.take_append_drop]
      rw [contents_cc_step E hn, ← hsplit]
      simp only [parentOr_step_stream _ _ _ s₁ s' s'e]
      exact reach_step c₁ (contract_perm _ _) c'

/-- **Vertices with the same root are connected**: for any lawful instance, if u and v
have the same root in `cc E`'s output, then v is reachable from u in E. -/
theorem cc_reach_of_root_eq {m S} [Monad m] [LawfulMonad m] [MonadResult m] [ExtMem m S]
    [LawfulExtMem m S] (E : S (Nat × Nat)) {u v : Nat}
    (h : parentOr (contents (result (cc E)).1) u = parentOr (contents (result (cc E)).1) v) :
    Reach (contents E) u v :=
  (root_eq_iff_reach (cc_reach_root E) (cc_edge_root E) u v).mp h

/-! ## The theorem -/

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

end ExtCC
