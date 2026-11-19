module

public import ExtCC.Laws
public import ExtCC.Relabel

/-!
# Correctness of relabeling (Section 3.2)

For any lawful instance, `relabel F I` computes RL(F, I) up to order:

  RL(F, I) = {(r(u), r(v)) : (u, v) ∈ I},  r(x) = p if (p, x) ∈ F, else x,

with r = `parentOr F`. If several arcs of F have child x, r(x) takes the parent from the
first; for a star forest there is at most one. No hypothesis on F is needed.

The proof: `simp` with the stream laws turns `relabel` into a statement about lists (sort
F and I by child, join, sort by first component, join). Two facts finish it:
* `find?_mergeSort_snd`: looking up child x in F sorted by child finds the same arc as
  looking it up in F, because the sort is stable. This is where the exact (stable) sort
  law is used.
* sorting only permutes (`List.mergeSort_perm`), and the result is compared up to
  permutation.
-/

public section

namespace ExtCC

open MonadResult LawfulExtMem

/-- r(x) in RL(F, I): the parent of `x` from the first arc `(p, x)` of `F`, or `x` itself
if `x` is not a child in `F`. -/
@[expose] def parentOr (F : List (Nat × Nat)) (x : Nat) : Nat :=
  match F.find? (fun a => a.2 == x) with
  | some (p, _) => p
  | none => x

/-- Stability, as used by relabeling: in `F` sorted by child, the first arc with child `x`
is the first arc with child `x` in `F`. The arcs with child `x` are sorted (equal keys),
so they stay a sublist after the sort (`List.sublist_mergeSort`); they are also a
permutation of the sorted list's arcs with child `x`, hence the same list. -/
theorem find?_mergeSort_snd (F : List (Nat × Nat)) (x : Nat) :
    (F.mergeSort fun a b => decide (a.2 ≤ b.2)).find? (fun a => a.2 == x) =
      F.find? (fun a => a.2 == x) := by
  let le := fun a b : Nat × Nat => decide (a.2 ≤ b.2)
  let p := fun a : Nat × Nat => a.2 == x
  have trans : ∀ a b c, le a b → le b c → le a c := by intro a b c; simp [le]; omega
  have total : ∀ a b, (le a b || le b a) = true := by intro a b; simp [le]; omega
  -- The arcs with child `x` are sorted by child: their keys are all `x`.
  have hsorted : (F.filter p).Pairwise (fun a b => le a b = true) := by
    rw [List.pairwise_filter]
    exact List.pairwise_of_forall fun a b ha hb => by simp_all [p, le]
  -- So they stay a sublist after sorting, and hence of the sorted list's arcs with child `x`.
  have hsub : List.Sublist (F.filter p) ((F.mergeSort le).filter p) := by
    have h := (List.sublist_mergeSort trans total hsorted (List.filter_sublist)).filter p
    rwa [List.filter_filter, show (fun a => p a && p a) = p by funext a; simp] at h
  -- Both lists have the same length, so they are equal.
  have hlen : ((F.mergeSort le).filter p).length = (F.filter p).length :=
    ((List.mergeSort_perm F le).filter p).length_eq
  rw [← List.head?_filter, ← List.head?_filter, hsub.eq_of_length hlen.symm]

/-- The join for second components replaces `v` by r(v). -/
theorem relabelSnd_find? (F : List (Nat × Nat)) (e : Nat × Nat) :
    relabelSnd e (F.find? fun a => a.2 == e.2) = (e.1, parentOr F e.2) := by
  unfold parentOr
  cases F.find? (fun a => a.2 == e.2) <;> rfl

/-- The join for first components replaces `u` by r(u). -/
theorem relabelFst_find? (F : List (Nat × Nat)) (e : Nat × Nat) :
    relabelFst e (F.find? fun a => a.2 == e.1) = (parentOr F e.1, e.2) := by
  unfold parentOr
  cases F.find? (fun a => a.2 == e.1) <;> rfl

/-- **Relabeling is correct** (the functional part of Lemma 3.4): for any lawful instance,
`relabel F I` is RL(F, I), up to order. -/
theorem relabel_perm {m S} [Monad m] [LawfulMonad m] [MonadResult m] [ExtMem m S]
    [LawfulExtMem m S] (F I : S (Nat × Nat)) :
    (contents (result (relabel F I)).1).Perm
      ((contents I).map fun e => (parentOr (contents F) e.1, parentOr (contents F) e.2)) := by
  -- The stream laws turn `relabel` into list operations.
  simp only [relabel, result_bind, result_pure, contents_sortBy, contents_mergeJoin]
  -- Lookups in sorted F are lookups in F; each join applies r to one component.
  simp only [find?_mergeSort_snd, relabelSnd_find?, relabelFst_find?]
  -- Sorting only permutes.
  refine ((List.mergeSort_perm _ _).map _).trans ?_
  rw [List.map_map]
  exact (List.mergeSort_perm _ _).map _

end ExtCC
