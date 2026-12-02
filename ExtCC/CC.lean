module

public import ExtCC.BaseCase
public import ExtCC.Contract

/-!
# Algorithm CC (Section 3)

Connected components of an edge list, as a forest of rooted stars (arcs `(root, child)`;
a vertex absent from the forest is its own root). Base case: if |E| ≤ M, solve in memory
(`baseCase`). Otherwise, the paper's five steps:

1. Split E into E₁ (the first ⌊|E|/2⌋ edges) and E₂ = E \ E₁ (the rest).
2. F₁ = CC(G₁), recursively, where G₁ = (V, E₁).
3. G′ = G / F₁, computed from E₂ only (`contract F₁ E₂`; see below).
4. F′ = CC(G′), recursively.
5. CC(G) = F′ ∪ RL(F′, F₁): F′ itself, plus F₁'s arcs with each endpoint relabelled by
   its parent in F′, if it has one (`relabel`).

**Deviation from step 3 as written.** The paper contracts all of E; `cc` contracts only
E₂. This gives |G′| ≤ |E₂| directly, which is what makes the second recursive call
smaller. The paper's E₁ edges would become loops and be dropped, but only because F₁ is
*complete*: both endpoints of every E₁ edge lie in the same star. So contracting only E₂
is correct only because the first recursive call is: connectivity (Lemma 3.1,
`cc_components`) uses that F₁ gives the endpoints of every E₁ edge the same root, which
the induction supplies (`cc_edge_root`). The paper's version needs only that each star
lies inside one component: an E₁ edge between two stars would survive into G′ and be
handled there. The star-forest theorem does not depend on this.

What step 5 does to an F₁ arc (r, v), given that F₁ and F′ are star forests (as the
induction in `cc_starForest` establishes):
* The leaf v does not occur in G′, since contraction replaced it by r. So v has no parent
  in F′ and keeps its label.
* The root r is replaced by its parent in F′ if it has one. If r does not occur in G′
  (no E₂ edge touches its star, or all such edges became loops), it has no parent in F′
  and keeps its label.

Either way r ends up as a vertex that is not a child in F′ (a root of F′, or absent from
it), so the arc does not create depth 2 with F′.

Termination: the recursion is on |E|. If |E| > M ≥ 1 then |E| ≥ 2, so
|E₁| = ⌊|E|/2⌋ < |E| and |G′| ≤ |E₂| = ⌈|E|/2⌉ < |E|.

Size: |CC(G)| ≤ 2|E|. The base case has at most one arc per endpoint; in the recursive
case |F′| + |RL(F′, F₁)| = |F′| + |F₁| ≤ 2|G′| + 2|E₁| ≤ 2|E₂| + 2|E₁| = 2|E|. The I/O
bound needs this: step 5 sorts F₁ and F′, and the recurrence T(E) ≤ 2·T(⌈E/2⌉) + c·sort(E)
(Lemma 4.1) only holds if the forests are O(|E|).

Proved: the output is a star forest whose vertices are vertices of G (`cc_starForest`,
`ExtCC/Proofs/CCStarForest.lean`), and two vertices have the same root exactly when they
are connected in G (`cc_components`, `ExtCC/Proofs/CCComponents.lean`): its stars are the
connected components of G.
-/

@[expose] public section

namespace ExtCC

/-- Algorithm CC: the connected components of the edge stream `E`, as a forest of rooted
stars with arcs `(root, child)`. Returns at most `2 * |E|` arcs. -/
def cc {m S} [Monad m] [ExtMem m S] (E : S (Nat × Nat)) :
    m {F : S (Nat × Nat) // ExtMem.length F ≤ 2 * ExtMem.length E} := do
  if h : ExtMem.length E ≤ ExtMem.memSize S then
    baseCase E h
  else
    -- Step 1: split into E₁ and E₂ = E \ E₁.
    let ⟨p, hp⟩ ← ExtMem.split E
    -- Step 2: F₁ = CC(G₁).
    let ⟨F₁, hF₁⟩ ← cc p.1
    -- Step 3: G′ = E₂ contracted by F₁ (only E₂: see the module docstring).
    let ⟨G', hG'⟩ ← contract F₁ p.2
    -- Step 4: F′ = CC(G′).
    let ⟨F', hF'⟩ ← cc G'
    -- Step 5: CC(G) = F′ ∪ RL(F′, F₁).
    let ⟨R, hR⟩ ← relabel F' F₁
    let ⟨out, hout⟩ ← ExtMem.append F' R
    pure ⟨out, by omega⟩
termination_by ExtMem.length E
decreasing_by
  all_goals have := ExtMem.memSize_pos (S := S); omega

end ExtCC
