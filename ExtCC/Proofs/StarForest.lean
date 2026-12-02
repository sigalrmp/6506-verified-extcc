module

public import ExtCC.Proofs.Graph
public import ExtCC.Proofs.Relabel
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup

/-!
# Star forests

The property the star-forest theorem proves of `cc`'s output, for lists of arcs
`(parent, child)`. Two equivalent forms:

* `IsStarForest F` (the definition used in statements): every vertex is a child at most
  once, and no parent is also a child. So every tree has depth ≤ 1 and there are no
  `(v, v)` arcs. Decidable, and invariant under reordering (`IsStarForest.perm`), which
  matters because `relabel_perm` and `contract_perm` describe outputs up to order.
* `IsStarForestOf r V F` (the paper's view): F is, up to order, the arcs `(r v, v)` for
  the vertices v of a duplicate-free list V with `r v ≠ v`, where the root function r
  is idempotent on V. This is the shape of the base case's output (`baseForest`).

`isStarForest_iff_exists` proves them equivalent. From a star forest, the root function
is `parentOr F` (r(x) of RL, Section 3.2), and the lemmas about it here are the ones the
proofs about step 3 (contraction) and step 5 (relabeling) of Algorithm CC use: on a star
forest, `parentOr F x` is never a child (`IsStarForest.parentOr_not_mem`), and it is the
parent of every arc's child (`IsStarForest.parentOr_eq`), and it does not depend on the
order of the arcs (`IsStarForest.parentOr_perm`).
-/

public section

namespace ExtCC

/-- F is a forest of rooted stars: (a) every vertex is a child at most once; (b) no parent
is also a child. -/
@[expose] def IsStarForest (F : List (Nat × Nat)) : Prop :=
  (F.map Prod.snd).Nodup ∧ ∀ a ∈ F, a.1 ∉ F.map Prod.snd

instance (F : List (Nat × Nat)) : Decidable (IsStarForest F) :=
  inferInstanceAs (Decidable ((F.map Prod.snd).Nodup ∧ ∀ a ∈ F, a.1 ∉ F.map Prod.snd))

/-- Being a star forest does not depend on the order of the arcs. -/
theorem IsStarForest.perm {F G : List (Nat × Nat)} (h : IsStarForest F) (p : F.Perm G) :
    IsStarForest G := by
  refine ⟨(p.map _).nodup_iff.mp h.1, fun a ha => ?_⟩
  rw [← (p.map Prod.snd).mem_iff]
  exact h.2 a (p.mem_iff.mpr ha)

/-! ## The root function `parentOr F` -/

/-- A vertex that is not a child keeps its label (any F). -/
theorem parentOr_of_not_mem {F : List (Nat × Nat)} {x : Nat} (hx : x ∉ F.map Prod.snd) :
    parentOr F x = x := by
  have : F.find? (fun a => a.2 == x) = none := List.find?_eq_none.mpr fun a ha h =>
    hx (List.mem_map.mpr ⟨a, ha, by simpa using h⟩)
  simp [parentOr, this]

/-- In a star forest, every arc's child is mapped to that arc's parent: the child occurs
in only one arc, so the first-match lookup finds this one. -/
theorem IsStarForest.parentOr_eq {F : List (Nat × Nat)} (h : IsStarForest F) {a : Nat × Nat}
    (ha : a ∈ F) : parentOr F a.2 = a.1 := by
  obtain ⟨b, hb⟩ : ∃ b, F.find? (fun c => c.2 == a.2) = some b :=
    Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨a, ha, by simp⟩)
  have hb2 : b.2 = a.2 := by simpa using List.find?_some hb
  obtain rfl : b = a := List.inj_on_of_nodup_map h.1 (List.mem_of_find?_eq_some hb) ha hb2
  rw [parentOr, hb]

/-- In a star forest, `parentOr F x` is never a child: either x is a child and this is
its parent (not a child, by (b)), or x is not a child and this is x. Step 3 of
Algorithm CC uses this: contraction relabels every endpoint by `parentOr F`, so no star
leaf of F survives. -/
theorem IsStarForest.parentOr_not_mem {F : List (Nat × Nat)} (h : IsStarForest F) (x : Nat) :
    parentOr F x ∉ F.map Prod.snd := by
  by_cases hx : x ∈ F.map Prod.snd
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    rw [h.parentOr_eq ha]
    exact h.2 a ha
  · rwa [parentOr_of_not_mem hx]

/-- Relabeling by F maps x to x itself or to a vertex of F (any F). -/
theorem parentOr_eq_or_mem (F : List (Nat × Nat)) (x : Nat) :
    parentOr F x = x ∨ parentOr F x ∈ endpoints F := by
  unfold parentOr
  split
  · next p c h => exact Or.inr (fst_mem_endpoints (List.mem_of_find?_eq_some h))
  · exact Or.inl rfl

/-- In a star forest, `parentOr F` is idempotent. -/
theorem IsStarForest.parentOr_parentOr {F : List (Nat × Nat)} (h : IsStarForest F) (x : Nat) :
    parentOr F (parentOr F x) = parentOr F x :=
  parentOr_of_not_mem (h.parentOr_not_mem x)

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

/-! ## The root-function form -/

/-- F is the star forest of the root function `r` on the vertices `V`: V has no
duplicates, `r` is idempotent on V, and F is, up to order, the arcs `(r v, v)` for
`v ∈ V` with `r v ≠ v` (`rootArc`, as in the base case). -/
@[expose] def IsStarForestOf (r : Nat → Nat) (V : List Nat) (F : List (Nat × Nat)) : Prop :=
  V.Nodup ∧ (∀ v ∈ V, r (r v) = r v) ∧ F.Perm (V.filterMap fun v => rootArc (v, r v))

/-- The children of the arcs `(r v, v)` are the vertices with `r v ≠ v`. -/
theorem map_snd_filterMap_rootArc (r : Nat → Nat) (V : List Nat) :
    (V.filterMap fun v => rootArc (v, r v)).map Prod.snd = V.filter fun v => r v ≠ v := by
  induction V with
  | nil => rfl
  | cons v V ih =>
    simp only [rootArc] at ih
    by_cases hv : r v = v <;> simp [rootArc, hv, ih]

/-- (b) ⇒ (a): the root-function form is a star forest. Children are distinct because V
is; a parent `r v` that were also a child would have `r (r v) ≠ r v`. -/
theorem IsStarForestOf.isStarForest {r : Nat → Nat} {V : List Nat} {F : List (Nat × Nat)}
    (h : IsStarForestOf r V F) : IsStarForest F := by
  obtain ⟨hV, hidem, hperm⟩ := h
  refine IsStarForest.perm ⟨?_, fun a ha hmem => ?_⟩ hperm.symm
  · rw [map_snd_filterMap_rootArc]
    exact hV.filter _
  · rw [map_snd_filterMap_rootArc, List.mem_filter] at hmem
    obtain ⟨v, hv, hva⟩ := List.mem_filterMap.mp ha
    simp only [rootArc] at hva
    split at hva
    · cases hva
    · cases hva
      simp only [ne_eq, decide_not, Bool.not_eq_eq_eq_not, Bool.not_true,
        decide_eq_false_iff_not] at hmem
      exact hmem.2 (hidem v hv)

/-- (a) ⇒ (b): a star forest is the root-function form of `parentOr F` on its children. -/
theorem IsStarForest.isStarForestOf {F : List (Nat × Nat)} (h : IsStarForest F) :
    IsStarForestOf (parentOr F) (F.map Prod.snd) F := by
  refine ⟨h.1, fun v _ => h.parentOr_parentOr v, ?_⟩
  rw [List.filterMap_map]
  have : ∀ a ∈ F, rootArc (a.2, parentOr F a.2) = some a := by
    intro a ha
    have hne : a.1 ≠ a.2 := fun he => h.2 a ha (he ▸ List.mem_map_of_mem ha)
    simp [rootArc, h.parentOr_eq ha, hne]
  rw [List.filterMap_congr (g := some) (by simpa using this), List.filterMap_some]

/-- The two forms are equivalent. -/
theorem isStarForest_iff_exists (F : List (Nat × Nat)) :
    IsStarForest F ↔ ∃ r V, IsStarForestOf r V F :=
  ⟨fun h => ⟨_, _, h.isStarForestOf⟩, fun ⟨_, _, h⟩ => h.isStarForest⟩

end ExtCC
