# Schedule (living document)

Starts from the weekly schedule in `docs/proposal.md` (Oct 16) and is updated as plans change. Every change gets an entry in the change log below, with the reason. The proposal itself stays as submitted.

## Current schedule

| Week ending | Goal | Course deliverable | Status |
|---|---|---|---|
| Oct 23 | Settle design choices; Lean setup; opaque stream interface; prototype relabeling | Progress report | Done. Contraction moved to Oct 30. |
| Oct 30 | Contraction; full algorithm in Lean with base case, termination and size facts; testing harness against naive CC; **laws for the stream interface; correctness proofs for relabeling and contraction (functional spec: output = E \ E₁ relabeled by star roots, loops dropped)** | Progress report | Done. |
| Nov 6 | Cost model (proof-model instance with I/O charges); **prove the proof model lawful (first, high priority)**; I/O lemmas for relabeling and contraction; minimal block device and external merge sort, **with tests that its sort is stable and its merge-join matches the laws** | Progress report | Done, except the block device and external merge sort (moved to Nov 13). |
| Nov 13 | **Minimal block device and external merge sort, with tests that its sort is stable and its merge-join matches the laws (first; moved from Nov 6), with peak-memory tracking (moved from Nov 20)**; I/O bound for connected components; first simulated-disk measurements; revised plan; **if time allows, the lemma that no star leaf of CC(G₁) survives contraction** (disjoint children in step 5; core of Lemma 3.2's proof) | Mid-term report | Done, except the no-star-leaf lemma (stretch; moved to Nov 20). The revised plan is the mid-term report's §7; the rows below follow it. |
| Nov 20 | **Star-forest theorem (moved from Nov 13)**, including the no-star-leaf lemma and root idempotence of the base case; **benchmarks in compiled code** across M and B on synthetic graph families as in Brodal et al.: device transfers against the closed-form bound (tightness), against the charges, and peak memory (tracking itself done Nov 13) | Progress report | Done: star-forest theorem proved (`cc_starForest`, no `sorry`); compiled sweeps on 7 machines × 7 families × 4 sizes, with textbook k and with k fixed at 3 (one deduplicated sweep, 656 runs). Proofs and benchmarks reviewed by Sigal and committed. |
| Nov 27 | Thanksgiving week, partly buffer; proofs of the block device's well-formedness invariant (per-operation lemmas, including external merge sort), replacing its runtime checks; if time allows, edge consistency and bounds for selection and MSF (target), C++ port (extended) | — | Done (2026-11-29), all awaiting Sigal's review: well-formedness proved for every device operation, including the external merge sort (runtime checks removed); edge consistency proved (`cc_components`, worktree); benchmark figures and a final-report material map (worktrees). Selection/MSF and the C++ port not started (Sigal chose the figures and material map for the overnight run). |
| Dec 4 | Analysis; final presentation and report; real-disk runs against Brodal et al. (extended) | Presentation (Dec 3), report (Dec 4) | |

## Open goal: proofs for the block device's runtime checks

`ExtCC/Device.lean` checks at run time what these lemmas would prove (then the checks can go). Lemmas 1–5 are about a successful run `(loop).run st = .ok r st'` of the operation's private loop.

1. `filterMap_wellFormed f s`: `WellFormed P r.1 (min r.2 s.length)` (no more records kept than read).
2. `split_wellFormed_fst s`: `WellFormed P r.1 (s.length / 2)`.
3. `split_wellFormed_snd s`: `WellFormed P r.2 (s.length - s.length / 2)`.
4. `append_wellFormed s t`: `WellFormed P r (s.length + t.length)`.
5. `store_wellFormed l`: `WellFormed P r l.length`.
6. `ofList_wellFormed l` (pure): `WellFormed P (chunks P.B l) l.length`.
7. `load_length s`: `load`'s loop collects `s.length` records (from `WellFormed.sum_size` and `s.wf`, once the loop is shown to collect the blocks' records in order).

Status (2026-11-29): done for 1–5, 7 and 9 (`filterMapBlocks_wellFormed`, `splitBlocks_wellFormed`, `appendBlocks_wellFormed`, `storeBlocks_wellFormed`, `loadBlocks_size`, `mergeJoinBlocks_wellFormed`), so those operations build from the proof and their checks are gone; 6 is moot (`ofList` now reuses `store`). 8 done too (`sortBlocks_wellFormed`), so every operation's check is gone; only the test-only `ofBlocks` checks at run time.

8. `sortBy_wellFormed key s`: a successful run of `sortBlocks key s` returns blocks with `WellFormed P r s.length`.

9. `mergeJoin_wellFormed keyA keyB f as bs`: a successful run of `mergeJoinBlocks` returns blocks with `WellFormed P r as.length`. The key invariant: `Writer.push` keeps "written blocks are full and the buffer holds fewer than B records"; `Writer.close` adds the nonempty last block.

Deadlines fall on Fridays; treat each as due before Shabbat (Friday afternoon).

## Change log

- **2026-11-29: Nov 27 row status filled in.** Device proofs (option C: `withSpec` attaches a lemma about every successful run to the loop's result) done for every operation, including the sort (the stretch goal); edge consistency, benchmark figures and a final-report material map done overnight by background agents, chosen by Sigal over selection/MSF bounds and the C++ port. All awaiting Sigal's review.

- **2026-10-23: contraction prototype moved from Oct 23 to Oct 30.** Busy week; relabeling, which contraction builds on, is done.
- **2026-10-23: relabeling correctness proof added to Oct 30.** The proposal had no standalone correctness proof for relabeling; it was implicit in the star-forest theorem (Nov 13). Doing it early, against explicit laws for the stream interface, lowers the risk of the mid-term week, which already holds the I/O bound, the star-forest theorem and the first measurements. The laws also make the "primitives are correct" assumption an explicit hypothesis.
- **2026-10-23: proof-model instance kept in Nov 6 (cost model).** An earlier draft of the progress report had pulled it into Oct 30; nothing that week needs it, since the list test instance is enough to run and test the code.
- **2026-10-23: contraction correctness split into three statements and scheduled.** (1) Functional spec (output = E \ E₁ relabeled by star roots, loops dropped) added to Oct 30: a short corollary of relabeling's proof once the laws exist. (2) "No star leaf survives contraction" (when CC(G₁) is a star forest) made an explicit lemma in Nov 13's star-forest work, since the star-forest theorem depends on it; do it Oct 30 if time allows. (3) Connectivity preservation (Lemma 3.1) stays with edge consistency, a target goal (Nov 27, if time allows).
- **2026-10-30: proof-model lawfulness and device tests added to Nov 6.** The stream laws (`ExtCC/Laws.lean`) are the "primitives are correct" assumptions every correctness proof rests on, so each instance used in proofs must be proved lawful: the list test instance this week, the proof model first thing once it exists. The simulated device won't be proved lawful, so its tests must check the two laws most likely to fail on a real implementation: sort stability and first-match merge-join.
- **2026-11-06: block device and external merge sort moved from Nov 6 to Nov 13; star-forest theorem moved from Nov 13 to Nov 20.** The cost-model design (machine parameters, charges, costs as parameters with a separate hypothesis, the memory hypothesis) took most of the week; everything else planned for Nov 6 is done. With the device added, Nov 13 would have held the device, the CC I/O bound, the star-forest theorem, first measurements and the mid-term report. The star-forest theorem is the riskiest proof (the base case's correctness means reasoning about hash-map updates), so it moves to Nov 20, which only had benchmarks, with the Nov 27 buffer right after it; the no-star-leaf lemma stays in Nov 13 as a stretch goal. The device goes first in Nov 13 so the Lean speed risk shows up early. Peak-memory tracking, which the device needs only for the benchmarks' assumption checks, goes with the Nov 20 benchmarks.
- **2026-11-11: device length invariant added as a later goal.** The device's size facts start as metadata with a runtime check, to fit this week. Sigal prefers the invariant (blocks hold exactly `len` records) in the type and proved; it is done this week if time allows, otherwise Nov 20 or the Nov 27 buffer.
- **2026-11-11 (later): device invariant moved into the type now, proofs deferred.** The metadata design couldn't give `load` its exact-length size fact without changing `ExtMem`. Sigal decided to put the full well-formedness invariant in the stream type now, with each operation's preservation lemma left as `sorry` and the runtime check kept; the proofs are the later goal (this week if time allows, else Nov 20 or Nov 27).
- **2026-11-11 (later still): device invariant discharged by its runtime check, not `sorry`.** With the device fallible (`EStateM`), the decidable well-formedness check can supply the invariant's proof directly, so the device has no `sorry`s; the per-operation proofs that would let it drop the checks remain the later goal.
- **2026-11-11: peak-memory tracking moved from Nov 20 to Nov 13.** It goes in with the external sort (start of device chunk 2), where memory discipline matters most (runs of M records, k + 1 merge buffers), rather than being retrofitted for the benchmarks.
- **2026-11-19: Nov 20 – Dec 4 rows updated to the mid-term report's remaining schedule (§7).** Nov 13 is done except the stretch no-star-leaf lemma, which joins the star-forest theorem on Nov 20. The Nov 20 row now names root idempotence of the base case (the star-forest proof needs it), and makes the benchmarks specific: compiled code rather than the interpreter, and tightness measured against the proved closed form as well as against the charges. The device well-formedness proofs are now firmly Nov 27 (previously "if not done earlier"); real-disk runs are compared against Brodal et al.
