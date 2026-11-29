module

public import ExtCC.Proofs.Contract
public import ExtCC.Proofs.StarForest

/-!
# No star leaf survives contraction (step 3 of Algorithm CC)

The vertices of G′ = `contract F E₂`, for any lawful instance:

* `mem_endpoints_contract`: every vertex of G′ is r(x) = `parentOr F x` for some vertex x
  of E₂ (any F). Contraction only relabels and drops loops, so it invents no vertices.
* `child_not_mem_endpoints_contract`: if F is a star forest, no child (star leaf) of F is
  a vertex of G′. This is the core of the proof of Lemma 3.2: each star of F becomes one
  supervertex, named by its root, so the leaves are gone. In step 5 it is what makes the
  children of CC(G′) (vertices of G′) disjoint from the children of RL(CC(G′), F) (leaves
  of F).

Both follow from `contract_perm`; the second also from `IsStarForest.parentOr_not_mem`
(on a star forest, `parentOr F x` is never a child).
-/

public section

namespace ExtCC

open MonadResult LawfulExtMem

/-- Vertices of G′ = `contract F E₂` are relabeled vertices of E₂: each is `parentOr F x`
for some endpoint x of E₂. No hypothesis on F. -/
theorem mem_endpoints_contract {m S} [Monad m] [LawfulMonad m] [MonadResult m] [ExtMem m S]
    [LawfulExtMem m S] (F E₂ : S (Nat × Nat)) {w : Nat}
    (hw : w ∈ endpoints (contents (result (contract F E₂)).1)) :
    ∃ x ∈ endpoints (contents E₂), w = parentOr (contents F) x := by
  obtain ⟨e, he, hwe⟩ := mem_endpoints.mp hw
  obtain ⟨he', -⟩ := List.mem_filter.mp ((contract_perm F E₂).mem_iff.mp he)
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he'
  rcases hwe with rfl | rfl
  · exact ⟨d.1, fst_mem_endpoints hd, rfl⟩
  · exact ⟨d.2, snd_mem_endpoints hd, rfl⟩

/-- **No star leaf survives contraction** (core of Lemma 3.2's proof): if F is a star
forest, no child of F is a vertex of G′ = `contract F E₂`. Every vertex of G′ is
`parentOr F x` (`mem_endpoints_contract`), which is never a child of a star forest. -/
theorem child_not_mem_endpoints_contract {m S} [Monad m] [LawfulMonad m] [MonadResult m]
    [ExtMem m S] [LawfulExtMem m S] (F E₂ : S (Nat × Nat)) (hF : IsStarForest (contents F))
    {v : Nat} (hv : v ∈ (contents F).map Prod.snd) :
    v ∉ endpoints (contents (result (contract F E₂)).1) := by
  intro h
  obtain ⟨x, -, rfl⟩ := mem_endpoints_contract F E₂ h
  exact hF.parentOr_not_mem x hv

end ExtCC
