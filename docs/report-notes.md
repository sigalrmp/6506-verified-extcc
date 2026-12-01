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

## Weaknesses to state

- **The simulated block device stores typed records, not bytes.** Each device stream is its own array of blocks of records of type α, and a counter in the monad counts block reads and writes. A byte-level device (one shared store with block addresses and serialized records) would need a serialization constraint on every `ExtMem` operation, since the interface's operations work for every record type. So the device checks *how many* blocks each operation touches, and that it stays within its charge, but not data layout on a real device (record sizes, how many records fit in a block, alignment). Block size B is counted in records throughout, the same as in the cost model.

- **The device's peak memory counts device buffers only.** Lists returned by `load` or passed to `store` belong to algorithm code and aren't counted, so the base case's in-memory data (up to |E| ≤ M edges in, up to 2|E| arcs out, plus the label map) never shows up in the measured peak. The measured "peak ≤ M" checks the machine model's assumption for the streaming primitives and the sort; the base case's memory is covered by the proved size lemmas instead (see "The base case uses O(M) memory" above).
- **The sort's in-memory step is assumed in place.** During run formation the device holds M records (counted) and sorts them with `List.mergeSort`, which builds a sorted copy that isn't counted, so actual memory is about 2M while the measured peak is M. This is the usual convention (the paper's sort bound assumes M records are sorted in memory); state it.

- **Benchmark coverage gaps** (details in `data/bench/README.md`). No path runs for M = 4096: the base case needs about one pass per step of a path's diameter, so its CPU time is quadratic in M on paths (transfer counts don't depend on this). Plots of scaling with M must show the path curve one point short and say why. The exact proof-model charge is computed only for |E| ≤ 2¹⁴; larger runs are compared with the proved bounds only. Cubes always have 16 components (16 layers of distance-1 generalized grids), so the regime where the number of components grows with |E| is not covered. The full-size runs are not checked against the naive oracle (too slow); small instances of every family are.
- **The device's `mergeJoin` stops reading `bs` once `as` is exhausted**, so its transfers can fall below the charge; this is the only source of the gap between device transfers and the charge with c = 2 (`deviceUpper` in `ExtCCTest/DeviceCC.lean`). Sigal decided to keep the early stop: the device counts the blocks it never reads in `skips`, and tests and benchmarks check transfers + skips = charge exactly (c = 2).

## Possible optimizations (decide once the cost model exists)

The implementation follows the paper step for step. Two changes would each save a sort and improve the explicit constants in the I/O bound:

- **Relabel only the root column in step 5.** In RL(CC(G′), CC(G₁)), the leaves of CC(G₁) never occur in G′, so relabeling second components is a no-op; only first components (the roots) need the sort and join. Depends on CC(G₁) being a star forest, so the star-forest proof would come first.
- **Share one sort of CC(G₁) by child.** Step 3 (contraction, via `relabel F₁ E₂`) sorts F₁ by child; step 5 (`relabel F′ F₁`) sorts F₁ by its second component, which is the same key. One sorted copy could serve both.
