module

public import ExtCC.ExtMem

/-!
# Relabeling (Section 3.2)

Given a rooted forest `F`, as arcs `(p(v), v)`, and an edge list `I`, relabeling replaces
each endpoint of each edge in `I` by its parent in `F`, if it has one:

  RL(F, I) = {(r(u), r(v)) : (u, v) ∈ I},  where r(x) = p(x) if (p(x), x) ∈ F, else x.

Each component is relabeled in place, so the orientation of `(parent, child)` arcs in `I`
is preserved (needed in step 5 of Algorithm CC, where `I` is itself a forest).

Implementation, following Section 3.2:
1. Sort `F` by child. (The paper says "by source vertex, v": it views each arc
   `(p(v), v)` as a pointer from `v` to its parent, so the source is the child `v`, the
   second component.)
2. Sort `I` by second component.
3. Merge-join `I` with `F`, replacing each second component `h` by `p` when `(p, h) ∈ F`.
4. Repeat steps 2 and 3 for first components.

Cost (Lemma 3.4): three sorts (`F` once, `I` twice) and two merge-joins, so
O(sort(|I|) + sort(|F|)). Sorted `F` is reused by both joins, with the same proof.

The definitions are `@[expose]`d so that proofs in other files (correctness and cost, for
a particular instance) can unfold them. They are generic, so exposing them reveals
nothing about any stream implementation.
-/

@[expose] public section

namespace ExtCC

/-- Join step for second components: edge `(s, h)` becomes `(s, p)` if the join found
the forest arc `(p, h)`, and is unchanged otherwise. -/
def relabelSnd (e : Nat × Nat) : Option (Nat × Nat) → Nat × Nat
  | some (p, _) => (e.1, p)
  | none => e

/-- Join step for first components: edge `(h, t)` becomes `(p, t)` if the join found the
forest arc `(p, h)`, and is unchanged otherwise. -/
def relabelFst (e : Nat × Nat) : Option (Nat × Nat) → Nat × Nat
  | some (p, _) => (p, e.2)
  | none => e

/-- `RL(F, I)`: relabel both endpoints of every edge in `I` by their parents in the
forest `F` (arcs `(parent, child)`). The result has exactly `|I|` edges. -/
def relabel {m S} [Monad m] [ExtMem m S] (F I : S (Nat × Nat)) :
    m {J : S (Nat × Nat) // ExtMem.length J = ExtMem.length I} := do
  -- Step 1: sort F by child (the paper's "source vertex" v of arc (p(v), v)).
  let ⟨F', hF, _⟩ ← ExtMem.sortBy Prod.snd F
  -- Step 2: sort I by second component.
  let ⟨I₁, hI₁, hlen₁⟩ ← ExtMem.sortBy Prod.snd I
  -- Step 3: relabel second components.
  let ⟨I₂, hlen₂⟩ ← ExtMem.mergeJoin Prod.snd Prod.snd relabelSnd I₁ F' hI₁ hF
  -- Step 4: repeat steps 2 and 3 for first components.
  let ⟨I₃, hI₃, hlen₃⟩ ← ExtMem.sortBy Prod.fst I₂
  let ⟨J, hlen₄⟩ ← ExtMem.mergeJoin Prod.fst Prod.snd relabelFst I₃ F' hI₃ hF
  pure ⟨J, by omega⟩

end ExtCC
