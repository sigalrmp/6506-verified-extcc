module

public import ExtCC.ExtMem
public import Std.Data.HashMap
public import Std.Data.HashSet

/-!
# Base case of Algorithm CC

When the edge list fits in memory (|E| ≤ M), Algorithm CC stops recursing: it loads the
edges, computes connected components in memory, and writes them out as a forest of rooted
stars. In the external-memory model only the `load` and `store` are charged; the
in-memory work is free. The paper leaves the base case open.

In-memory algorithm: min-label propagation, run to a fixpoint.
1. Labels live in a hash map; a vertex not in the map is its own label, so every vertex
   starts labelled by itself.
2. A pass goes through the edges once; for each edge (u, w), both endpoints take the
   smaller of their two labels. The pass reports whether any label decreased.
3. Repeat passes until one changes nothing (a fixpoint), rather than for a fixed number
   of rounds.
4. The vertices are the distinct endpoints of the edges (isolated vertices are not
   represented, as elsewhere in the project). Output the arc (r v, v) for every vertex v
   whose final label r v differs from v. No (r, r) arc is ever emitted.

Termination: labels never increase, and a pass that reports a change
strictly decreased at least one label, so the sum of the labels of all endpoints (a
`Nat`) strictly decreases (`potential_relaxAll_lt`).

Why the result is a star forest (proved: `baseForest_inv`, `ExtCC/Proofs/BaseCase.lean`):
at the fixpoint, every edge has equal labels at its endpoints (a pass meeting an edge with
unequal labels would lower one), so labels are constant on each component. Each label is
also a vertex of its own component, so `r` is idempotent and no parent of the output is a
child. (Since r v ≤ v, r v is moreover the smallest vertex of v's component; that is not
proved.)

Speed: each pass is O(|E|) expected hash-map operations, and the number of passes is at
most about the largest component's diameter plus one (|V| in the worst case, a path).
Deduplicating the vertices uses a hash set, O(|E|) expected.

Size: at most one arc per distinct endpoint, so at most 2|E| arcs (`length_baseForest_le`).
This is what `cc`'s size fact |cc E| ≤ 2|E| rests on in the base case.
-/

@[expose] public section

namespace ExtCC

/-! ## Vertices -/

/-- Both endpoints of every edge, with repetitions. -/
def endpoints (E : List (Nat × Nat)) : List Nat :=
  E.flatMap fun e => [e.1, e.2]

theorem endpoints_cons (e : Nat × Nat) (E : List (Nat × Nat)) :
    endpoints (e :: E) = e.1 :: e.2 :: endpoints E := by
  simp [endpoints]

/-- Drop repeated elements, keeping first occurrences; `seen` holds those already kept. -/
def dedupWith (seen : Std.HashSet Nat) : List Nat → List Nat
  | [] => []
  | v :: vs => if seen.contains v then dedupWith seen vs else v :: dedupWith (seen.insert v) vs

/-- Distinct endpoints of the edges. -/
def vertices (E : List (Nat × Nat)) : List Nat :=
  dedupWith ∅ (endpoints E)

theorem mem_endpoints {v : Nat} {E : List (Nat × Nat)} :
    v ∈ endpoints E ↔ ∃ e ∈ E, v = e.1 ∨ v = e.2 := by
  simp [endpoints]

/-- `dedupWith seen l` keeps exactly the elements of `l` not already in `seen`. -/
theorem mem_dedupWith {v : Nat} (l : List Nat) :
    ∀ seen : Std.HashSet Nat, v ∈ dedupWith seen l ↔ v ∈ l ∧ seen.contains v = false := by
  induction l with
  | nil => intro _; simp [dedupWith]
  | cons a vs ih =>
    intro seen
    unfold dedupWith
    split
    · rename_i h
      rw [ih seen]
      by_cases hv : v = a
      · subst hv; simp [h]
      · simp [hv]
    · rename_i h
      rw [List.mem_cons, ih (seen.insert a), Std.HashSet.contains_insert]
      by_cases hv : v = a
      · subst hv; simp_all
      · simp [hv, Ne.symm hv]

/-- `dedupWith` never keeps an element twice. -/
theorem nodup_dedupWith (l : List Nat) :
    ∀ seen : Std.HashSet Nat, (dedupWith seen l).Nodup := by
  induction l with
  | nil => intro _; simp [dedupWith]
  | cons a vs ih =>
    intro seen
    unfold dedupWith
    split
    · exact ih seen
    · refine List.nodup_cons.2 ⟨?_, ih (seen.insert a)⟩
      rw [mem_dedupWith]
      simp [Std.HashSet.contains_insert]

/-- The vertices are exactly the endpoints of the edges. -/
theorem mem_vertices {v : Nat} {E : List (Nat × Nat)} : v ∈ vertices E ↔ v ∈ endpoints E := by
  simp [vertices, mem_dedupWith]

/-- Each vertex is listed once. -/
theorem nodup_vertices (E : List (Nat × Nat)) : (vertices E).Nodup :=
  nodup_dedupWith _ ∅

/-! ## Label propagation -/

/-- Current label of `v`; a vertex not in the table is its own label. -/
def label (lab : Std.HashMap Nat Nat) (v : Nat) : Nat :=
  lab.getD v v

/-- Process one edge: both endpoints take the smaller of their two labels. The flag
records whether any label has decreased so far in this pass.

Both old labels are read before either insert, so the inserts are the last use of `lab`
and update the map in place instead of copying it (see `scripts/timing/BaseCase.lean`). -/
def relaxEdge : Std.HashMap Nat Nat × Bool → Nat × Nat → Std.HashMap Nat Nat × Bool
  | (lab, changed), e =>
    let a := label lab e.1
    let b := label lab e.2
    let m := min a b
    ((lab.insert e.1 m).insert e.2 m, changed || decide (m < a) || decide (m < b))

/-- One pass over all edges, starting with the flag cleared. -/
def relaxAll (E : List (Nat × Nat)) (lab : Std.HashMap Nat Nat) :
    Std.HashMap Nat Nat × Bool :=
  E.foldl relaxEdge (lab, false)

/-- Termination measure: the sum of the labels of all endpoints. Only used in proofs. -/
def potential (E : List (Nat × Nat)) (lab : Std.HashMap Nat Nat) : Nat :=
  ((endpoints E).map (label lab)).sum

/-! ### Termination -/

theorem label_relaxEdge_le (st : Std.HashMap Nat Nat × Bool) (e : Nat × Nat) (x : Nat) :
    label (relaxEdge st e).1 x ≤ label st.1 x := by
  unfold relaxEdge label
  simp only [Std.HashMap.getD_insert, beq_iff_eq]
  by_cases h₂ : e.2 = x
  · subst h₂; simp; omega
  · by_cases h₁ : e.1 = x
    · subst h₁; simp [h₂]; omega
    · simp [h₁, h₂]

/-- After processing edge `(u, w)`, `u` has the smaller of the two old labels. -/
theorem label_relaxEdge_fst (st : Std.HashMap Nat Nat × Bool) (e : Nat × Nat) :
    label (relaxEdge st e).1 e.1 = min (label st.1 e.1) (label st.1 e.2) := by
  unfold relaxEdge label
  simp only [Std.HashMap.getD_insert, beq_iff_eq]
  split <;> simp

/-- After processing edge `(u, w)`, `w` has the smaller of the two old labels. -/
theorem label_relaxEdge_snd (st : Std.HashMap Nat Nat × Bool) (e : Nat × Nat) :
    label (relaxEdge st e).1 e.2 = min (label st.1 e.1) (label st.1 e.2) := by
  unfold relaxEdge label
  simp

/-- If a step sets the flag, it was already set, or one of the edge's endpoints got a
strictly smaller label. -/
theorem relaxEdge_changed (st : Std.HashMap Nat Nat × Bool) (e : Nat × Nat)
    (h : (relaxEdge st e).2 = true) :
    st.2 = true ∨ label (relaxEdge st e).1 e.1 < label st.1 e.1 ∨
      label (relaxEdge st e).1 e.2 < label st.1 e.2 := by
  rw [label_relaxEdge_fst, label_relaxEdge_snd]
  simp only [relaxEdge, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with (h | h) | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

theorem label_foldl_le (L : List (Nat × Nat)) :
    ∀ (st : Std.HashMap Nat Nat × Bool) (x : Nat),
      label (L.foldl relaxEdge st).1 x ≤ label st.1 x := by
  induction L with
  | nil => intro st x; exact Nat.le_refl _
  | cons e L ih =>
    intro st x
    exact Nat.le_trans (ih (relaxEdge st e) x) (label_relaxEdge_le st e x)

/-- If a pass ends with the flag set, it started set, or some endpoint of the processed
edges ended with a strictly smaller label. -/
theorem foldl_changed (L : List (Nat × Nat)) :
    ∀ (st : Std.HashMap Nat Nat × Bool), (L.foldl relaxEdge st).2 = true →
      st.2 = true ∨ ∃ x ∈ endpoints L, label (L.foldl relaxEdge st).1 x < label st.1 x := by
  induction L with
  | nil => intro st h; exact Or.inl h
  | cons e L ih =>
    intro st h
    simp only [List.foldl_cons] at h ⊢
    have hle := label_foldl_le L (relaxEdge st e)
    rcases ih (relaxEdge st e) h with h' | ⟨x, hx, hlt⟩
    · rcases relaxEdge_changed st e h' with h'' | h'' | h''
      · exact Or.inl h''
      · exact Or.inr ⟨e.1, by simp [endpoints], Nat.lt_of_le_of_lt (hle e.1) h''⟩
      · exact Or.inr ⟨e.2, by simp [endpoints], Nat.lt_of_le_of_lt (hle e.2) h''⟩
    · have hx' : x ∈ endpoints (e :: L) := by
        simp only [endpoints, List.flatMap_cons, List.mem_append] at hx ⊢; exact Or.inr hx
      exact Or.inr ⟨x, hx', Nat.lt_of_lt_of_le hlt (label_relaxEdge_le st e x)⟩

theorem sum_map_le {l : List Nat} {f g : Nat → Nat} (hle : ∀ x, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih => simp only [List.map_cons, List.sum_cons]; have := hle a; omega

/-- Pointwise ≤ everywhere and < somewhere on the list gives a strictly smaller sum. -/
theorem sum_map_lt {l : List Nat} {f g : Nat → Nat} (hle : ∀ x, f x ≤ g x)
    (hlt : ∃ x ∈ l, f x < g x) : (l.map f).sum < (l.map g).sum := by
  induction l with
  | nil => simp at hlt
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    simp only [List.mem_cons, exists_eq_or_imp] at hlt
    rcases hlt with h | h
    · have := sum_map_le (l := l) hle; omega
    · have := ih h; have := hle a; omega

/-- A pass that reports a change strictly decreases the potential. -/
theorem potential_relaxAll_lt (E : List (Nat × Nat)) (lab : Std.HashMap Nat Nat)
    (h : (relaxAll E lab).2 = true) : potential E (relaxAll E lab).1 < potential E lab := by
  unfold potential relaxAll at *
  rcases foldl_changed E (lab, false) h with h' | ⟨x, hx, hlt⟩
  · simp at h'
  · exact sum_map_lt (label_foldl_le E (lab, false)) ⟨x, hx, hlt⟩

/-- Run passes until one changes nothing; return that stable table. -/
def fixLabels (E : List (Nat × Nat)) (lab : Std.HashMap Nat Nat) : Std.HashMap Nat Nat :=
  if _h : (relaxAll E lab).2 then fixLabels E (relaxAll E lab).1 else lab
termination_by potential E lab
decreasing_by exact potential_relaxAll_lt E lab (by assumption)

/-! ## Output -/

/-- `(v, r v)` for every vertex `v`, where `r v` is its label at the fixpoint. -/
def roots (E : List (Nat × Nat)) : List (Nat × Nat) :=
  let lab := fixLabels E ∅
  (vertices E).map fun v => (v, label lab v)

/-- Turn a `(vertex, root)` entry into the forest arc `(root, vertex)`, unless the vertex
is its own root. -/
def rootArc (vr : Nat × Nat) : Option (Nat × Nat) :=
  if vr.2 = vr.1 then none else some (vr.2, vr.1)

/-- The base case's forest of rooted stars, as arcs `(root, child)`. -/
def baseForest (E : List (Nat × Nat)) : List (Nat × Nat) :=
  (roots E).filterMap rootArc

/-! ## Size -/

theorem length_dedupWith_le (l : List Nat) :
    ∀ seen : Std.HashSet Nat, (dedupWith seen l).length ≤ l.length := by
  induction l with
  | nil => intro _; exact Nat.le_refl _
  | cons v vs ih =>
    intro seen
    unfold dedupWith
    split
    · have := ih seen; simp; omega
    · have := ih (seen.insert v); simp; omega

theorem length_endpoints (E : List (Nat × Nat)) : (endpoints E).length = 2 * E.length := by
  induction E with
  | nil => rfl
  | cons e E ih => rw [endpoints_cons]; simp only [List.length_cons]; omega

theorem length_vertices_le (E : List (Nat × Nat)) : (vertices E).length ≤ 2 * E.length := by
  have := length_dedupWith_le (endpoints E) ∅
  have := length_endpoints E
  unfold vertices; omega

/-- The base case outputs at most 2|E| arcs. -/
theorem length_baseForest_le (E : List (Nat × Nat)) : (baseForest E).length ≤ 2 * E.length :=
  calc (baseForest E).length ≤ (roots E).length := List.length_filterMap_le _ _
    _ = (vertices E).length := by simp [roots]
    _ ≤ 2 * E.length := length_vertices_le E

/-! ## The base case on streams -/

/-- The base case, for an edge stream that fits in memory: load it, compute the star
forest in memory, store the result. Budget: one scan for the load and one for the store. -/
def baseCase {m S} [Monad m] [ExtMem m S] (E : S (Nat × Nat))
    (h : ExtMem.length E ≤ ExtMem.memSize S) :
    m {F : S (Nat × Nat) // ExtMem.length F ≤ 2 * ExtMem.length E} := do
  let ⟨l, hl⟩ ← ExtMem.load E h
  let ⟨F, hF⟩ ← ExtMem.store (baseForest l)
  pure ⟨F, by have := length_baseForest_le l; omega⟩

end ExtCC
