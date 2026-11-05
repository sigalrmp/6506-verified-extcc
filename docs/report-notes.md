# Notes for reports

Material to include in upcoming reports, collected as we go.

## Figures

- `figures/paper-sec3.2-relabeling.png`: screenshot of Section 3.2 (Relabeling) from Abello, Buchsbaum, Westbrook (2002). Show it next to `relabel` in `ExtCC/Relabel.lean` to illustrate that the Lean code follows the paper's steps one-for-one. Cite the paper in the caption.

## Deviations from the paper

- **Contraction uses only E \ E₁** (`ExtCC/Contract.lean`; design decision confirmed 2026-10-22). The paper's step 3 contracts all of E, and the E₁ edges become loops. We contract only E \ E₁, which makes |G′| ≤ ⌈E/2⌉ immediate, so termination needs no argument about loops. Trade-off: correctness now needs CC(G₁) to be *complete* (every E₁ edge's endpoints share a star), not just *sound* (each star lies inside one component), because an E₁ edge between two stars would no longer survive into G′ to be fixed there. The induction hypothesis supplies completeness. Only connectivity correctness (Lemma 3.1) is affected, not the star-forest theorem.
- **Termination at |E| = 1.** Whichever half of the split gets ⌈|E|/2⌉ has size 1 when |E| = 1, so the recursion only terminates because the base case covers E ≤ M with M ≥ 1. Worth one sentence in the report.

## Assumptions of the cost model to state

- **Primitive costs depend only on lengths.** Each primitive's cost is a function of its input and output lengths, so the model assumes data-independent costs. True of the primitives used (external merge sort does the same I/O on every input of a given size), but it is an assumption.

- **The base case uses O(M) memory, not M.** With |E| ≤ M edges loaded, the base case also holds the vertex list, its dedup set, the label map and the output, each at most 2|E| entries. The threshold stays |E| ≤ M (as in the paper's Lemma 4.1, which leaves constants inside the O); lowering it to M/c would only rename M, and c would depend on an accounting convention for in-memory space (a vertex vs an edge record, hash-table overhead), which the model doesn't have. In-memory work is free in the I/O model, so the I/O bound is unaffected. The simulated device can't see this memory either. State the bounds with the lemmas that prove them (`length_vertices_le`, `length_baseForest_le`, and the label-map bound if proved).

## Possible optimizations (decide once the cost model exists)

The implementation follows the paper step for step. Two changes would each save a sort and improve the explicit constants in the I/O bound:

- **Relabel only the root column in step 5.** In RL(CC(G′), CC(G₁)), the leaves of CC(G₁) never occur in G′, so relabeling second components is a no-op; only first components (the roots) need the sort and join. Depends on CC(G₁) being a star forest, so the star-forest proof would come first.
- **Share one sort of CC(G₁) by child.** Step 3 (contraction, via `relabel F₁ E₂`) sorts F₁ by child; step 5 (`relabel F′ F₁`) sorts F₁ by its second component, which is the same key. One sorted copy could serve both.
