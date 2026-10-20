# Research Proposal: Verified I/O Bounds for External-Memory Connectivity in Lean

Oct 16, 2026 · Sigal Minsky-Primus · 6.506 Algorithm Engineering

## Project summary

I will implement the connected-components algorithm of Abello, Buchsbaum and Westbrook [1] in Lean 4 and prove a machine-checked bound on its I/O cost [2]. Sorts, scans and merges are charged by explicit Aggarwal–Vitter-style formulas. The bound assumes that these primitives stay under their charges and that each one's working state fits in memory, and benchmarks on a simulated disk test both assumptions. I will prove that the output is a well-formed forest of stars, aim to prove that no component is split, and test full correctness against a naive algorithm, since the novelty is in the cost. I found no published implementation of this algorithm, and no machine-checked I/O bound for any external-memory algorithm.

## Motivation

The papers in this course prove bounds about pseudocode, but what runs is an implementation. This project starts to bridge that gap by proving an I/O bound about the executable code, given explicit charges for the stream primitives it is built from; the benchmarks then test whether those charges hold. Abello et al.'s algorithm suits verification because it is purely functional and built entirely from sorts and scans, so the Lean code can be the published algorithm itself.

## Goals and methods

**Core:**

- **Implementation.** A Lean implementation of the algorithm, which computes components on half the edges, contracts the graph by the result, recurses on the contracted graph, and combines the answers by relabeling. It is written against an opaque stream interface whose only operations are charged sorts, scans and merges, so the code cannot do uncharged I/O. Its recursion, with an in-memory base case, is well-founded on the edge count, so the size facts the cost proofs need are proved along with it.
- **Correctness.** A proof that the output is a forest of rooted stars, a well-formedness property that the trivial labeling also satisfies, plus testing against a naive connected-components algorithm on random graphs and hand-built edge cases.
- **Cost model.** A reusable I/O cost model following CSLib's TimeM [3], whose building blocks (contraction, relabeling) carry their own machine-checked lemmas. A scan of N items is charged ⌈N/B⌉ (a merge is charged per input) and a sort c·⌈N/B⌉·(1 + ⌈log_k⌈N/M⌉⌉), with k ≤ M/B and c fixed in the first week.
- **I/O bound.** A machine-checked bound for connected components with explicit constants, proved by induction on the recurrence T(E) ≤ 2·T(⌈E/2⌉) + c·sort(E). It assumes that the stream primitives are correct and stay under their charges, and that each one's working state fits in memory M.
- **Benchmarks.** A simulated block device with memory M and block size B that counts transfers and peak memory, with the streams and an unverified external merge sort running on it. On synthetic graphs like those in [4], I will compare the measurements with the bound, measure how tight it is, and check both assumptions.

**Target (optional):**

- A proof of edge consistency (both endpoints of every input edge get the same label), showing that no component is split.
- I/O bounds for selection and minimum spanning forest from the same paper, testing whether the cost model is reusable.

**Extended:** a C++ port on STXXL and real-disk runs against Brodal et al.'s implementations [4].

**Stretch:** a full correctness proof, a verified external sort, machine-checked memory bounds, and block-level verification.

## Related work

**External-memory connectivity.** Aggarwal and Vitter [2] introduced the I/O model, in which sort(N) = Θ((N/B) log_{M/B}(N/B)) is the basic primitive. Early external graph algorithms simulated PRAM algorithms; Abello et al. [1] instead proposed a functional approach built entirely from sorts and scans, which is what makes their algorithms natural to write as pure functions. Brodal et al. [4] ran the most thorough experimental study of external connectivity I found, tuning Karger–Klein–Tarjan, Borůvka and Sibeyn's algorithm on STXXL, and found Sibeyn's simple algorithm a strong contender. They did not implement [1], and none of these implementations is verified. I will borrow their methodology: graph classes, varying V/M, and counting I/Os.

**Verified cost analysis.** The approach closest to mine is the cost monad, used by Danielsson [5] in Agda and by CSLib's TimeM [3] in Lean, whose design I will follow. Other approaches use time credits in separation logic, refinement down to LLVM, cost-aware type theory, or automatic bound inference, and Nipkow et al. [6] survey verified analyses of textbook algorithms. All of these count RAM steps, credits, or work and span; I found none that targets the I/O model.

**Verified graph algorithms.** Graph algorithms have been verified for correctness in several provers, but I know of no verified external-memory graph algorithm. I will use Lean 4 and Mathlib.

## Open questions

- **Design choices.** The exact stream API, the base-case algorithm, how isolated vertices are represented, and whether to target Lemma 4.1's bound or Theorem 4.2's sharper one for dense graphs. I will settle these in the first week.
- **Is the Lean code fast enough to benchmark?** Boxing and reference-counting overhead may keep it too slow for graphs where external memory matters. The simulated device can use a small M, so the core benchmarks can still show external-memory behavior on modest graphs; the risk falls mainly on the real-disk runs. Building the device by Nov 6 surfaces it early.

## Weekly schedule (tentative)

| Week ending | Goal | Course deliverable |
|---|---|---|
| Oct 23 | Settle design choices; Lean setup; opaque stream interface; prototype contraction and relabeling | Progress report |
| Oct 30 | Full algorithm in Lean, with termination and size facts; testing harness against naive CC | Progress report |
| Nov 6 | Cost model; I/O lemmas for relabeling and contraction; minimal block device and external merge sort | Progress report |
| Nov 13 | I/O bound for connected components; star-forest theorem; first simulated-disk measurements; revised plan | Mid-term report |
| Nov 20 | Benchmarks across M and B on synthetic graphs | Progress report |
| Nov 27 | Thanksgiving week, partly buffer; if time allows, edge consistency and bounds for selection and MSF (target); C++ port (extended) | — |
| Dec 4 | Real-disk runs (extended); analysis; final presentation and report | Presentation (Dec 3), report (Dec 4) |

## References

1. J. Abello, A. L. Buchsbaum, J. R. Westbrook. A Functional Approach to External Graph Algorithms. *Algorithmica* 32(3):437–458, 2002.
2. A. Aggarwal and J. S. Vitter. The Input/Output Complexity of Sorting and Related Problems. *Communications of the ACM* 31(9):1116–1127, 1988.
3. C. Barrett, S. Chaudhuri, F. Montesi, J. Grundy, P. Kohli, L. de Moura, A. Rademaker, S. Yingchareonthawornchai. CSLib: The Lean Computer Science Library. arXiv:2602.04846, 2026.
4. G. S. Brodal, R. Fagerberg, D. Hammer, U. Meyer, M. Penschuck, H. Tran. An Experimental Study of External Memory Algorithms for Connected Components. SEA, LIPIcs 190, 23:1–23:23, 2021.
5. N. A. Danielsson. Lightweight Semiformal Time Complexity Analysis for Purely Functional Data Structures. POPL, pp. 133–144, 2008.
6. T. Nipkow, M. Eberl, M. P. L. Haslbeck. Verified Textbook Algorithms: A Biased Survey. ATVA, LNCS 12302, pp. 25–53, 2020.

## Appendix: AI use

**Tool.** Claude (Anthropic), used through the claude.ai app.

**Brainstorming.** I discussed candidate project ideas with Claude, including which course algorithms suit formal verification, Dafny versus Lean, and work/span versus I/O cost models. I suggested Abello et al.'s algorithms, and Claude agreed they were a strong fit after reviewing the course readings.

**Literature search.** Claude searched the web for related work. I went through its sources, chose the relevant ones to read (in part or in whole) and cite and base my proposal on. Claude formatted the reference entries; I checked them against the sources.

**Writing.** Claude drafted all sections of this proposal from our discussion. I gave comments and worked with Claude to come to a result that matched my vision, and then revised and reworded by hand.
