module

public import ExtCC.Proofs.StarForest

/-!
# Correctness of the base case

The base case's output is a star forest whose vertices are vertices of its input
(`baseForest_inv`), and on streams it is `baseForest` of the input (`contents_baseCase`).
These are the base case of the star-forest theorem for `cc`.

Write r for the labels `label (fixLabels E ∅)` at the fixpoint. `baseForest E` is the
list of arcs (r v, v) for the vertices v with r v ≠ v, i.e. the root-function form
`IsStarForestOf r (vertices E)`, so the star-forest part comes down to r (r v) = r v
(`label_fixLabels_idem`). Three steps:

1. **Every vertex reaches its label** (`reach_label_fixLabels`): v is joined to its current
   label by a path of edges of E, at every point of the computation. Relaxing an edge
   (u, w) gives u the label min(r u, r w); if that is r w, then u – w – … – r w is a path.
   (The simpler invariant r (r v) = r v does not hold during the passes: a vertex can
   hold a label whose own label has since dropped.)
2. **At the fixpoint, labels agree across every edge** (`label_eq_of_stable`): a pass that
   reports no change lowered no label, so it met every edge with equal labels, and it left
   the labels as they were.
3. **Labels are constant along paths** (`label_eq_of_reach`), by induction on the path.
   Since v reaches r v, r v and r (r v) are equal.

No invented vertices: if r v ≠ v, the path from v to r v ends with an edge, so r v is an
endpoint of E (`mem_endpoints_of_reach`).

Reachability is `Reach E` (`ExtCC/Proofs/Graph.lean`), the reflexive-transitive closure of
`Adj E` (joined by an edge, in either direction).
-/

public section

namespace ExtCC

/-! ## One edge -/

/-- Processing edge `e` leaves the labels of other vertices alone. -/
theorem label_relaxEdge_of_ne (st : Std.HashMap Nat Nat × Bool) (e : Nat × Nat) {x : Nat}
    (h₁ : x ≠ e.1) (h₂ : x ≠ e.2) : label (relaxEdge st e).1 x = label st.1 x := by
  unfold relaxEdge label
  simp only [Std.HashMap.getD_insert, beq_iff_eq]
  simp [Ne.symm h₁, Ne.symm h₂]

/-- Step 1 for one edge of `E`: if every vertex reaches its label before, it does after. -/
theorem reach_label_relaxEdge {E : List (Nat × Nat)} {st : Std.HashMap Nat Nat × Bool}
    {e : Nat × Nat} (he : e ∈ E) (h : ∀ v, Reach E v (label st.1 v)) (x : Nat) :
    Reach E x (label (relaxEdge st e).1 x) := by
  obtain ⟨h12, h21⟩ := reach_of_mem he
  by_cases h₁ : x = e.1
  · rw [h₁, label_relaxEdge_fst]
    rcases Nat.le_total (label st.1 e.1) (label st.1 e.2) with hle | hle
    · rw [Nat.min_eq_left hle]; exact h e.1
    · rw [Nat.min_eq_right hle]; exact h12.trans (h e.2)
  by_cases h₂ : x = e.2
  · rw [h₂, label_relaxEdge_snd]
    rcases Nat.le_total (label st.1 e.1) (label st.1 e.2) with hle | hle
    · rw [Nat.min_eq_left hle]; exact h21.trans (h e.1)
    · rw [Nat.min_eq_right hle]; exact h e.2
  · rw [label_relaxEdge_of_ne st e h₁ h₂]; exact h x

/-- Step 2 for one edge: a step that leaves the flag cleared started with it cleared, met
the edge with equal labels, and changed no label. -/
theorem relaxEdge_stable {st : Std.HashMap Nat Nat × Bool} {e : Nat × Nat}
    (h : (relaxEdge st e).2 = false) :
    st.2 = false ∧ label st.1 e.1 = label st.1 e.2 ∧
      ∀ x, label (relaxEdge st e).1 x = label st.1 x := by
  have hab : st.2 = false ∧ label st.1 e.1 = label st.1 e.2 := by
    obtain ⟨lab, changed⟩ := st
    simp only [relaxEdge, Bool.or_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt] at h
    change changed = false ∧ label lab e.1 = label lab e.2
    exact ⟨h.1.1, by omega⟩
  refine ⟨hab.1, hab.2, fun x => ?_⟩
  by_cases h₁ : x = e.1
  · rw [h₁, label_relaxEdge_fst, hab.2, Nat.min_self]
  by_cases h₂ : x = e.2
  · rw [h₂, label_relaxEdge_snd, hab.2, Nat.min_self]
  · exact label_relaxEdge_of_ne st e h₁ h₂

/-! ## One pass -/

theorem reach_label_foldl {E : List (Nat × Nat)} (L : List (Nat × Nat)) (hL : ∀ e ∈ L, e ∈ E) :
    ∀ st : Std.HashMap Nat Nat × Bool, (∀ v, Reach E v (label st.1 v)) →
      ∀ v, Reach E v (label (L.foldl relaxEdge st).1 v) := by
  induction L with
  | nil => intro st h; exact h
  | cons e L ih =>
    intro st h
    exact ih (fun e' he' => hL e' (List.mem_cons_of_mem _ he')) _
      (reach_label_relaxEdge (hL e (by simp)) h)

/-- Once set, the flag stays set for the rest of the pass. -/
theorem foldl_flag (L : List (Nat × Nat)) :
    ∀ st : Std.HashMap Nat Nat × Bool, st.2 = true → (L.foldl relaxEdge st).2 = true := by
  induction L with
  | nil => intro st h; exact h
  | cons e L ih =>
    intro st h
    obtain ⟨lab, changed⟩ := st
    exact ih _ (by simp_all [relaxEdge])

/-- Step 2 for a pass: if the flag is still cleared at the end, every edge met equal
labels, and the labels at the end are those at the start. -/
theorem foldl_stable (L : List (Nat × Nat)) :
    ∀ st : Std.HashMap Nat Nat × Bool, (L.foldl relaxEdge st).2 = false →
      (∀ e ∈ L, label st.1 e.1 = label st.1 e.2) ∧
        ∀ x, label (L.foldl relaxEdge st).1 x = label st.1 x := by
  induction L with
  | nil => intro st _; exact ⟨by simp, fun _ => rfl⟩
  | cons e L ih =>
    intro st h
    simp only [List.foldl_cons] at h ⊢
    have hstep : (relaxEdge st e).2 = false := by
      cases hs : (relaxEdge st e).2
      · rfl
      · rw [foldl_flag L _ hs] at h; exact h
    obtain ⟨-, heq, hsame⟩ := relaxEdge_stable hstep
    obtain ⟨hL, hfin⟩ := ih _ h
    refine ⟨fun e' he' => ?_, fun x => (hfin x).trans (hsame x)⟩
    rcases List.mem_cons.mp he' with rfl | he'
    · exact heq
    · rw [← hsame, ← hsame]; exact hL e' he'

/-- At a pass that reports no change, the labels agree across every edge. -/
theorem label_eq_of_stable {E : List (Nat × Nat)} {lab : Std.HashMap Nat Nat}
    (h : (relaxAll E lab).2 = false) : ∀ e ∈ E, label lab e.1 = label lab e.2 :=
  (foldl_stable E (lab, false) h).1

/-! ## The fixpoint -/

/-- Step 1 through `fixLabels`. -/
theorem reach_label_fixLabels (E : List (Nat × Nat)) (lab : Std.HashMap Nat Nat)
    (h : ∀ v, Reach E v (label lab v)) : ∀ v, Reach E v (label (fixLabels E lab) v) := by
  induction lab using fixLabels.induct E with
  | case1 lab hc ih =>
    rw [fixLabels]; simp only [hc, ↓reduceDIte]
    exact ih (reach_label_foldl E (fun _ he => he) (lab, false) h)
  | case2 lab hc =>
    rw [fixLabels]; simp only [hc]
    exact h

/-- `fixLabels` returns a table on which a pass reports no change. -/
theorem relaxAll_fixLabels (E : List (Nat × Nat)) (lab : Std.HashMap Nat Nat) :
    (relaxAll E (fixLabels E lab)).2 = false := by
  induction lab using fixLabels.induct E with
  | case1 lab hc ih => rw [fixLabels]; simp only [hc, ↓reduceDIte]; exact ih
  | case2 lab hc => rw [fixLabels]; simp only [hc]; simpa using hc

/-- Step 3: if labels agree across every edge, they agree along every path. -/
theorem label_eq_of_reach {E : List (Nat × Nat)} {r : Nat → Nat}
    (h : ∀ e ∈ E, r e.1 = r e.2) {u w : Nat} (huw : Reach E u w) : r u = r w := by
  induction huw with
  | refl => rfl
  | tail _ hadj ih =>
    rcases hadj with hadj | hadj
    · exact ih.trans (h _ hadj)
    · exact ih.trans (h _ hadj).symm

/-- Every vertex reaches its final label. -/
theorem reach_label_final (E : List (Nat × Nat)) (v : Nat) :
    Reach E v (label (fixLabels E ∅) v) :=
  reach_label_fixLabels E ∅ (fun v => by
    rw [show label ∅ v = v by simp [label]]; exact Relation.ReflTransGen.refl) v

/-- **The final labels are idempotent**: r (r v) = r v. -/
theorem label_fixLabels_idem (E : List (Nat × Nat)) (v : Nat) :
    label (fixLabels E ∅) (label (fixLabels E ∅) v) = label (fixLabels E ∅) v :=
  (label_eq_of_reach (label_eq_of_stable (relaxAll_fixLabels E ∅))
    (reach_label_final E v)).symm

/-! ## The output -/

/-- `baseForest E` in root-function form: the arcs (r v, v) for the vertices with
r v ≠ v. -/
theorem baseForest_eq (E : List (Nat × Nat)) :
    baseForest E = (vertices E).filterMap fun v => rootArc (v, label (fixLabels E ∅) v) := by
  simp only [baseForest, roots, List.filterMap_map, Function.comp_def]

/-- The base case's output is the star forest of its final labels on its vertices. -/
theorem baseForest_isStarForestOf (E : List (Nat × Nat)) :
    IsStarForestOf (label (fixLabels E ∅)) (vertices E) (baseForest E) := by
  refine ⟨nodup_vertices E, fun v _ => label_fixLabels_idem E v, ?_⟩
  rw [baseForest_eq]

/-- **The base case is correct** (base case of the star-forest theorem): its output is a
star forest, and every vertex of it is a vertex of the input. -/
theorem baseForest_inv (E : List (Nat × Nat)) :
    IsStarForest (baseForest E) ∧ endpoints (baseForest E) ⊆ endpoints E := by
  refine ⟨(baseForest_isStarForestOf E).isStarForest, fun x hx => ?_⟩
  obtain ⟨a, ha, hxa⟩ := mem_endpoints.mp hx
  rw [baseForest_eq] at ha
  obtain ⟨v, hv, hva⟩ := List.mem_filterMap.mp ha
  simp only [rootArc] at hva
  split at hva
  · cases hva
  · rename_i hne
    cases hva
    rcases hxa with rfl | rfl
    · exact mem_endpoints_of_reach (reach_label_final E v) (Ne.symm hne)
    · exact mem_vertices.mp hv

open MonadResult LawfulExtMem in
/-- On streams, for any lawful instance, the base case outputs `baseForest` of its
input. -/
theorem contents_baseCase {m S} [Monad m] [LawfulMonad m] [MonadResult m] [ExtMem m S]
    [LawfulExtMem m S] (E : S (Nat × Nat)) (h : ExtMem.length E ≤ ExtMem.memSize S) :
    contents (result (baseCase E h)).1 = baseForest (contents E) := by
  simp [baseCase]

end ExtCC
