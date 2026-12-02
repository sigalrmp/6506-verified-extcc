module

public import ExtCC.Proofs.Contract
public import ExtCC.Proofs.StarForest

/-!
# No star leaf survives contraction

The vertices of the contracted edges `contract F E`, for any lawful instance:

* `mem_endpoints_contract`: every vertex of `contract F E` is r(x) = `parentOr F x` for
  some vertex x of E (any F). Contraction only relabels and drops loops, so it invents no
  vertices.
* `child_not_mem_endpoints_contract`: if F is a star forest, no child (star leaf) of F is
  a vertex of `contract F E`. This is the core of the proof of Lemma 3.2: each star of F
  becomes one supervertex, named by its root, so the leaves are gone. In Algorithm CC,
  where step 3's G′ is `contract F₁ E₂`, it is what makes the children of CC(G′) (vertices
  of G′) disjoint from the children of RL(CC(G′), F₁) (leaves of F₁) in step 5.

Both follow from `contract_perm`; the second also from `IsStarForest.parentOr_not_mem`
(on a star forest, `parentOr F x` is never a child).
-/

public section

namespace ExtCC

open MonadResult LawfulExtMem

/-- Vertices of `contract F E` are relabeled vertices of E: each is `parentOr F x`
for some endpoint x of E. No hypothesis on F. -/
theorem mem_endpoints_contract {m S} [Monad m] [LawfulMonad m] [MonadResult m] [ExtMem m S]
    [LawfulExtMem m S] (F E : S (Nat × Nat)) {w : Nat}
    (hw : w ∈ endpoints (contents (result (contract F E)).1)) :
    ∃ x ∈ endpoints (contents E), w = parentOr (contents F) x := by
  obtain ⟨e, he, hwe⟩ := mem_endpoints.mp hw
  obtain ⟨he', -⟩ := List.mem_filter.mp ((contract_perm F E).mem_iff.mp he)
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he'
  rcases hwe with rfl | rfl
  · exact ⟨d.1, fst_mem_endpoints hd, rfl⟩
  · exact ⟨d.2, snd_mem_endpoints hd, rfl⟩

/-- **No star leaf survives contraction** (core of Lemma 3.2's proof): if F is a star
forest, no child of F is a vertex of `contract F E`. Every vertex of `contract F E` is
`parentOr F x` (`mem_endpoints_contract`), which is never a child of a star forest. -/
theorem child_not_mem_endpoints_contract {m S} [Monad m] [LawfulMonad m] [MonadResult m]
    [ExtMem m S] [LawfulExtMem m S] (F E : S (Nat × Nat)) (hF : IsStarForest (contents F))
    {v : Nat} (hv : v ∈ (contents F).map Prod.snd) :
    v ∉ endpoints (contents (result (contract F E)).1) := by
  intro h
  obtain ⟨x, -, rfl⟩ := mem_endpoints_contract F E h
  exact hF.parentOr_not_mem x hv

end ExtCC
