module

public import ExtCC.Relabel

/-!
# Contraction (Lemma 3.5)

Step 3 of Algorithm CC: G′ = G / CC(G₁). Because CC(G₁) is a forest of rooted stars,
contracting by it amounts to relabeling every vertex by its star's root (the root is the
supervertex, as in the proof of Lemma 3.2) and dropping the loops this creates. A star
leaf's parent is its root, and a root (or a vertex absent from the forest) keeps its own
label, so one round of `relabel` does it.

**Assumption, not checked by the code.** `contract F E₂` equals the contraction only when
`F` is a star forest with arcs `(root, leaf)`: each vertex has at most one parent, and no
parent is itself a child (depth 1). If `F` had depth 2, one round would leave some
vertices pointing at a non-root; if a vertex had two parents, `mergeJoin`'s first match
would pick one of them (still one output edge per input edge, but not a contraction).
The correctness theorem for `contract` must take this as an explicit hypothesis, and CC's
output spec must supply it for the result of the first recursive call.

**Deviation from step 3 as written.** The paper contracts all of E; we contract only
E \ E₁ (the second half of the split). This gives |G′| ≤ |E \ E₁| directly, which is what
makes the second recursive call smaller. The paper's E₁ edges would become loops and be
dropped, but only because CC(G₁) is *complete*: both endpoints of every E₁ edge lie in the
same star. So this version is correct only relative to the first recursive call, and
connectivity correctness (Lemma 3.1) needs that lemma. (The paper's version needs only
that each star lies inside one component: an E₁ edge between two stars would survive into
G′ and be handled there.) The functional spec of `contract` and the star-forest theorem
do not depend on it.

Parallel edges are kept, as in the paper; only the size bound matters for the recursion.

Cost: `relabel` (Lemma 3.4) plus one scan to drop loops, so O(sort(|E \ E₁|) + sort(|F|)).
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

/-- `G / F` restricted to the edges `E₂`: relabel each endpoint by its star root in `F`
(arcs `(root, leaf)`), then drop loops. The result has at most `|E₂|` edges. This is a
contraction only if `F` is a star forest (see the module docstring); the code runs on any
`F`. -/
def contract {m S} [Monad m] [ExtMem m S] (F E₂ : S (Nat × Nat)) :
    m {G : S (Nat × Nat) // ExtMem.length G ≤ ExtMem.length E₂} := do
  let ⟨R, hR⟩ ← relabel F E₂
  let ⟨G, hG⟩ ← ExtMem.filterMap dropLoop R
  pure ⟨G, by omega⟩

end ExtCC
