# Schedule (living document)

Starts from the weekly schedule in `docs/proposal.md` (Oct 16) and is updated as plans change. Every change gets an entry in the change log below, with the reason. The proposal itself stays as submitted.

## Current schedule

| Week ending | Goal | Course deliverable | Status |
|---|---|---|---|
| Oct 23 | Settle design choices; Lean setup; opaque stream interface; prototype relabeling | Progress report | Done. Contraction moved to Oct 30. |
| Oct 30 | Contraction; full algorithm in Lean with base case, termination and size facts; testing harness against naive CC; **laws for the stream interface; correctness proofs for relabeling and contraction (functional spec: output = E \ E₁ relabeled by star roots, loops dropped)** | Progress report | Done. |
| Nov 6 | Cost model (proof-model instance with I/O charges); **prove the proof model lawful (first, high priority)**; I/O lemmas for relabeling and contraction; minimal block device and external merge sort, **with tests that its sort is stable and its merge-join matches the laws** | Progress report | Done, except the block device and external merge sort (moved to Nov 13). |
| Nov 13 | **Minimal block device and external merge sort, with tests that its sort is stable and its merge-join matches the laws (first; moved from Nov 6)**; I/O bound for connected components; first simulated-disk measurements; revised plan; **if time allows, the lemma that no star leaf of CC(G₁) survives contraction** (disjoint children in step 5; core of Lemma 3.2's proof) | Mid-term report | |
| Nov 20 | **Star-forest theorem (moved from Nov 13)**, including the no-star-leaf lemma if not done; benchmarks across M and B on synthetic graphs, **with peak memory** | Progress report | |
| Nov 27 | Thanksgiving week, partly buffer; if time allows, edge consistency and bounds for selection and MSF (target); C++ port (extended) | — | |
| Dec 4 | Real-disk runs (extended); analysis; final presentation and report | Presentation (Dec 3), report (Dec 4) | |

Deadlines fall on Fridays; treat each as due before Shabbat (Friday afternoon).

## Change log

- **2026-10-23: contraction prototype moved from Oct 23 to Oct 30.** Busy week; relabeling, which contraction builds on, is done.
- **2026-10-23: relabeling correctness proof added to Oct 30.** The proposal had no standalone correctness proof for relabeling; it was implicit in the star-forest theorem (Nov 13). Doing it early, against explicit laws for the stream interface, lowers the risk of the mid-term week, which already holds the I/O bound, the star-forest theorem and the first measurements. The laws also make the "primitives are correct" assumption an explicit hypothesis.
- **2026-10-23: proof-model instance kept in Nov 6 (cost model).** An earlier draft of the progress report had pulled it into Oct 30; nothing that week needs it, since the list test instance is enough to run and test the code.
- **2026-10-23: contraction correctness split into three statements and scheduled.** (1) Functional spec (output = E \ E₁ relabeled by star roots, loops dropped) added to Oct 30: a short corollary of relabeling's proof once the laws exist. (2) "No star leaf survives contraction" (when CC(G₁) is a star forest) made an explicit lemma in Nov 13's star-forest work, since the star-forest theorem depends on it; do it Oct 30 if time allows. (3) Connectivity preservation (Lemma 3.1) stays with edge consistency, a target goal (Nov 27, if time allows).
- **2026-10-30: proof-model lawfulness and device tests added to Nov 6.** The stream laws (`ExtCC/Laws.lean`) are the "primitives are correct" assumptions every correctness proof rests on, so each instance used in proofs must be proved lawful: the list test instance this week, the proof model first thing once it exists. The simulated device won't be proved lawful, so its tests must check the two laws most likely to fail on a real implementation: sort stability and first-match merge-join.
- **2026-11-06: block device and external merge sort moved from Nov 6 to Nov 13; star-forest theorem moved from Nov 13 to Nov 20.** The cost-model design (machine parameters, charges, costs as parameters with a separate hypothesis, the memory hypothesis) took most of the week; everything else planned for Nov 6 is done. With the device added, Nov 13 would have held the device, the CC I/O bound, the star-forest theorem, first measurements and the mid-term report. The star-forest theorem is the riskiest proof (the base case's correctness means reasoning about hash-map updates), so it moves to Nov 20, which only had benchmarks, with the Nov 27 buffer right after it; the no-star-leaf lemma stays in Nov 13 as a stretch goal. The device goes first in Nov 13 so the Lean speed risk shows up early. Peak-memory tracking, which the device needs only for the benchmarks' assumption checks, goes with the Nov 20 benchmarks.
