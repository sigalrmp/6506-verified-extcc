module

public import ExtCC.Relabel

/-!
# Contraction (Lemma 3.5)

`contract F E` contracts the edges `E` by the forest `F`: G / F restricted to `E`. Because
`F` is a forest of rooted stars, contracting by it amounts to relabeling every vertex by
its star's root (the root is the supervertex, as in the proof of Lemma 3.2) and dropping
the loops this creates. A star leaf's parent is its root, and a root (or a vertex absent
from the forest) keeps its own label, so one round of `relabel` does it. Algorithm CC uses
it in step 3 (`ExtCC/CC.lean`).

**Assumption, not checked by the code.** `contract F E` equals the contraction only when
`F` is a star forest with arcs `(root, leaf)`: each vertex has at most one parent, and no
parent is itself a child (depth 1). If `F` had depth 2, one round would leave some
vertices pointing at a non-root; if a vertex had two parents, `mergeJoin`'s first match
would pick one of them (still one output edge per input edge, but not a contraction).
The functional spec `contract_perm` holds for any `F`; the facts that need a star forest
(`child_not_mem_endpoints_contract`) take it as a hypothesis.

Parallel edges are kept, as in the paper; only the size bound matters for the recursion.

Cost: `relabel` (Lemma 3.4) plus one scan to drop loops, so O(sort(|E|) + sort(|F|)).
-/

@[expose] public section

namespace ExtCC

/-- Drop an edge if it is a loop. -/
def dropLoop (e : Nat × Nat) : Option (Nat × Nat) :=
  if e.1 = e.2 then none else some e

@[simp] theorem dropLoop_eq_none (e : Nat × Nat) : dropLoop e = none ↔ e.1 = e.2 := by
  unfold dropLoop; split <;> simp_all

@[simp] theorem dropLoop_eq_some (e e' : Nat × Nat) :
    dropLoop e = some e' ↔ e' = e ∧ e.1 ≠ e.2 := by
  unfold dropLoop; split <;> simp_all [eq_comm]

/-- Dropping loops with `filterMap` is filtering out loops. The list form the contraction
spec will be stated in. -/
@[simp] theorem filterMap_dropLoop (l : List (Nat × Nat)) :
    l.filterMap dropLoop = l.filter (fun e => e.1 != e.2) := by
  induction l with
  | nil => rfl
  | cons e l ih => by_cases h : e.1 = e.2 <;> simp [dropLoop, h, ih]

/-- `G / F` restricted to the edges `E`: relabel each endpoint by its star root in `F`
(arcs `(root, leaf)`), then drop loops. The result has at most `|E|` edges. This is a
contraction only if `F` is a star forest (see the module docstring); the code runs on any
`F`. -/
def contract {m S} [Monad m] [ExtMem m S] (F E : S (Nat × Nat)) :
    m {G : S (Nat × Nat) // ExtMem.length G ≤ ExtMem.length E} := do
  let ⟨R, hR⟩ ← relabel F E
  let ⟨G, hG⟩ ← ExtMem.filterMap dropLoop R
  pure ⟨G, by omega⟩

end ExtCC
