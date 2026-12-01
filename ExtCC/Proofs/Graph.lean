module

public import ExtCC.BaseCase
public import Mathlib.Logic.Relation

/-!
# Edge lists

Basic facts about graphs given as lists of edges (or arcs), used by the correctness proofs:
membership in `endpoints` (the vertices of an edge list), and reachability.

`Adj E u w` says `u` and `w` are joined by an edge of `E` in either direction, and
`Reach E` is its reflexive-transitive closure (Mathlib's `Relation.ReflTransGen`): `w` is
reachable from `u` along edges of `E`.
-/

public section

namespace ExtCC

/-! ## Endpoints -/

theorem mem_endpoints_append {v : Nat} {A B : List (Nat × Nat)} :
    v ∈ endpoints (A ++ B) ↔ v ∈ endpoints A ∨ v ∈ endpoints B := by
  simp [endpoints]

theorem fst_mem_endpoints {a : Nat × Nat} {F : List (Nat × Nat)} (ha : a ∈ F) :
    a.1 ∈ endpoints F :=
  mem_endpoints.mpr ⟨a, ha, Or.inl rfl⟩

theorem snd_mem_endpoints {a : Nat × Nat} {F : List (Nat × Nat)} (ha : a ∈ F) :
    a.2 ∈ endpoints F :=
  mem_endpoints.mpr ⟨a, ha, Or.inr rfl⟩

/-- A child is a vertex. -/
theorem mem_endpoints_of_mem_map_snd {v : Nat} {F : List (Nat × Nat)}
    (hv : v ∈ F.map Prod.snd) : v ∈ endpoints F := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
  exact snd_mem_endpoints ha

/-- The vertices of a list do not depend on its order. -/
theorem mem_endpoints_of_perm {A B : List (Nat × Nat)} (p : A.Perm B) {v : Nat} :
    v ∈ endpoints A ↔ v ∈ endpoints B := by
  simp only [mem_endpoints]
  exact ⟨fun ⟨e, he, h⟩ => ⟨e, p.mem_iff.mp he, h⟩, fun ⟨e, he, h⟩ => ⟨e, p.mem_iff.mpr he, h⟩⟩

/-! ## Reachability -/

/-- `u` and `w` are joined by an edge of `E`, in either direction. -/
@[expose] def Adj (E : List (Nat × Nat)) (u w : Nat) : Prop := (u, w) ∈ E ∨ (w, u) ∈ E

/-- `w` is reachable from `u` along edges of `E` (in zero or more steps). -/
@[expose] def Reach (E : List (Nat × Nat)) : Nat → Nat → Prop := Relation.ReflTransGen (Adj E)

/-- An edge of `E` joins its endpoints, in both directions. -/
theorem reach_of_mem {E : List (Nat × Nat)} {e : Nat × Nat} (he : e ∈ E) :
    Reach E e.1 e.2 ∧ Reach E e.2 e.1 :=
  ⟨.single (Or.inl (by simpa using he)), .single (Or.inr (by simpa using he))⟩

/-- If `w ≠ u` is reachable from `u`, the last step of the path is an edge into `w`, so
`w` is an endpoint. -/
theorem mem_endpoints_of_reach {E : List (Nat × Nat)} {u w : Nat} (huw : Reach E u w)
    (hne : u ≠ w) : w ∈ endpoints E := by
  induction huw with
  | refl => exact absurd rfl hne
  | tail _ hadj _ =>
    rcases hadj with hadj | hadj
    · exact snd_mem_endpoints hadj
    · exact fst_mem_endpoints hadj

/-- Reachability is symmetric, since `Adj E` is. -/
theorem Reach.symm {E : List (Nat × Nat)} {u w : Nat} (h : Reach E u w) : Reach E w u := by
  induction h with
  | refl => exact .refl
  | tail _ hab ih => exact Relation.ReflTransGen.head (Or.symm hab) ih

/-- Paths in G become paths in E if every edge of G (in either direction) does. -/
theorem Reach.lift {G E : List (Nat × Nat)} (hadj : ∀ a b, Adj G a b → Reach E a b) {u w : Nat}
    (h : Reach G u w) : Reach E u w := by
  induction h with
  | refl => exact .refl
  | tail _ hab ih => exact ih.trans (hadj _ _ hab)

/-- More edges, more paths. -/
theorem Reach.mono {E E' : List (Nat × Nat)} (hE : ∀ e ∈ E, e ∈ E') {u w : Nat}
    (h : Reach E u w) : Reach E' u w :=
  h.lift fun _ _ hab => .single (Or.imp (hE _) (hE _) hab)

end ExtCC
