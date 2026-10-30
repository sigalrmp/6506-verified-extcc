module

public import ExtCC.Contract
public import ExtCC.Proofs.Relabel

/-!
# Correctness of contraction (Lemma 3.5, functional part)

For any lawful instance, `contract F E₂` is E₂ relabeled by r = `parentOr F`, with loops
dropped, up to order. A corollary of `relabel_perm`: `contract` is `relabel` followed by
a `filterMap` that drops loops, and that `filterMap` is a filter (`filterMap_dropLoop`),
which preserves permutations.

No hypothesis on F. That this is the contraction G / F needs F to be a star forest; that
belongs to the star-forest work.
-/

public section

namespace ExtCC

open MonadResult LawfulExtMem

/-- **Contraction is correct** (functional part of Lemma 3.5): for any lawful instance,
`contract F E₂` is E₂ with both endpoints relabeled by r and loops dropped, up to order. -/
theorem contract_perm {m S} [Monad m] [LawfulMonad m] [MonadResult m] [ExtMem m S]
    [LawfulExtMem m S] (F E₂ : S (Nat × Nat)) :
    (contents (result (contract F E₂)).1).Perm
      (((contents E₂).map fun e => (parentOr (contents F) e.1, parentOr (contents F) e.2)).filter
        fun e => e.1 != e.2) := by
  simp only [contract, result_bind, result_pure, contents_filterMap, filterMap_dropLoop]
  exact (relabel_perm F E₂).filter _

end ExtCC
