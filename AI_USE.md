# AI use log

A running record for the final report's AI-use appendix and personal reflection. The course policy requires documenting which tools were used, how, and specifically what content was generated or revised with AI, plus examples of what the tools got right or wrong. Add an entry after each session or task.

## Entry format

```
### YYYY-MM-DD: tool: short title
- Asked for:
- AI produced or changed: (files, definitions, theorems; generated vs. revised)
- What I changed or verified:
- AI got right / wrong:
```

## Before 10/20

AI use for the proposal (brainstorming, literature search, drafting) is documented in the appendix of `docs/proposal.md`.

## Entries

### 2026-10-20: Claude (claude.ai app): week planning and repo setup
- Asked for: my next deadline and goals based on the course policy and my proposal; a plan for the week; a way to carry project context into Claude Code.
- AI produced or changed:
  - Identified the next deadline (progress report, Fri 10/23) and this week's goals from the proposal schedule.
  - Suggested a plan for the week: Tue setup and design decisions; Wed relabeling and contraction; Thu testing and the progress report (moved up because of Shabbat).
  - Suggested design choices (target Lemma 4.1; naive base case; isolated vertices not represented; contract only E \ E₁; a merge-join in the stream API). **Not yet adopted.**
  - Generated `CLAUDE.md` and this log, and converted my proposal PDF to `docs/proposal.md` (text unchanged apart from fixing PDF-extraction artifacts).
- What I changed or verified: *(to fill in: e.g., checked proposal.md against the PDF; decided on each design suggestion)*
- AI got right / wrong: *(to fill in)*

### 2026-10-20: Claude Code (Opus 5.5): basic repo and Lean setup
- Asked for: basic repo setup (directory structure, Lean/Mathlib project), no stream interface or algorithm code.
- AI produced or changed:
  - Moved `proposal.md` to `docs/proposal.md` (where `CLAUDE.md` says it lives). Content unchanged.
  - Generated the Lean project with `lake init ExtCC math` on Lean `v4.35.0`, pinned to Mathlib `v4.35.0` (latest stable tag at the time). Files: `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`, `ExtCC.lean`, `ExtCC/Basic.lean`. Downloaded Mathlib's prebuilt cache.
  - Revised template output: `lakefile.toml` turns off the copyright-header linter; `ExtCC/Basic.lean` replaced with a one-line `norm_num` smoke test; deleted the template's `create-release.yml` and `update.yml` workflows (they create GitHub releases/tags and PRs); trimmed `lean_action_ci.yml` to only run `lake build` (removed docgen/Pages deployment).
  - Revised `.gitignore` (deduplicated `.lake`, added `.DS_Store`) and `README.md` (one-paragraph description plus build commands).
  - Updated `CLAUDE.md`: pinned versions, project layout, the open module-system question, status checkbox for "Lean project builds".
  - Chose the library name `ExtCC` (easy to rename now).
- What I changed or verified: *(to fill in: e.g., ran `lake build` myself; OK with the name `ExtCC`; decided on CI and the module system)*
- AI got right / wrong: *(to fill in)*

### 2026-10-20: Claude Code (Opus 5.5): file the source paper
- Asked for: nothing specific; I added the paper PDF to the repo root.
- AI produced or changed: renamed and moved it to `docs/abello-buchsbaum-westbrook-2002.pdf`, the path `CLAUDE.md` uses. File contents unchanged. Flagged that it may be a browser print of the Springer page rather than the article PDF (made by PDFium, 20 pages, browser-title filename); it couldn't check the contents because no PDF tools are installed.
- What I changed or verified: *(to fill in: does it contain Sections 3 and 4.1 in full?)*
- AI got right / wrong: *(to fill in)*

### 2026-10-20: Claude Code (Opus 5.5): replace the source paper PDF
- Asked for: replace the browser-printed PDF with the version I downloaded.
- AI produced or changed: replaced `docs/abello-buchsbaum-westbrook-2002.pdf` with the downloaded article PDF (22 pages, TeX-generated, from Springer's PDF link for DOI 10.1007/s00453-001-0088-5). The old 20-page PDFium print is gone. File contents unchanged.
- What I changed or verified: *(to fill in)*
- AI got right / wrong: *(to fill in: was the earlier suspicion that the first PDF was a web-page print correct?)*

### 2026-10-22: Claude Code (Opus 5.5): design decisions and adding CSLib
- Asked for: what to do first today; recommendations on the open design decisions.
- AI produced or changed:
  - Recommended a choice for each open design decision. I confirmed most of them (see `CLAUDE.md` → Design decisions); I deferred the base case, and I chose differently on CSLib (real TimeM, wrapped, instead of mirroring it) and on the module system (adopt it now instead of deferring).
  - Suggested two stream operations not on the original list: concatenation (for step 5's union) and free length (for the E ≤ M check).
  - Added CSLib as a dependency in `lakefile.toml`, pinned to commit `0b1e3680`; `lake update cslib` changed `lake-manifest.json` (CSLib added, Mathlib and the other dependencies unchanged). Checked that `Cslib.Algorithms.Lean.TimeM` builds and imports from a `module` file.
  - Updated `CLAUDE.md`: confirmed/deferred/open design decisions, CSLib pin, lint note.
- What I changed or verified: I pushed back on the CSLib claim (below).
- AI got right / wrong:
  - **Wrong:** Claude said CSLib had no v4.35.0 version and that depending on it would mean moving to a v4.36 release candidate. It had only checked CSLib's git tags. I doubted this; checking the commit history showed CSLib was on stable v4.35.0 from Oct 13–16 with an identical Mathlib pin, just untagged. That error would have pushed me toward copying TimeM instead of using it.

### 2026-10-22: Claude Code (Opus 5.5): opaque stream type
- Asked for: the stream type (first step of the stream interface), after confirming narrow load/store for the base case.
- AI produced or changed:
  - Generated `ExtCC/Stream.lean`: `DiskStream α` (structure with private constructor and private `data : List α`), `DiskStream.contents` (noncomputable spec view, so executable code can't call it), `DiskStream.length` (free), and `length_eq : s.length = s.contents.length`. Made `ExtCC.lean` a module importing it; deleted `ExtCC/Basic.lean`.
  - Wrote a scratch "attack" file trying to read or forge a stream from outside the module: private field access, positional projection `s.1`, anonymous-constructor match, `DiskStream.rec`, `contents` in executable code, and `unfold contents` in a proof all fail. **`DiskStream.casesOn s id` succeeds**: a real hole.
  - Tried closing it with a hidden `def DiskStream α := List α`: this blocks the leaks but fails to compile ("locally inferred compilation type differs…", a module-system compiler limitation). Also tried a public structure behind a hidden alias (same compiler error) and a private structure behind an exposed alias (not allowed). Left the structure version in place with the hole documented in its docstring and in `CLAUDE.md` → Open.
  - Updated `CLAUDE.md`: load/store decision, layout, open `casesOn` hole.
- What I changed or verified: *(to fill in: decide how to close the `casesOn` hole)*
- AI got right / wrong:
  - Claude's first version assumed a private constructor and field were enough for opacity; its own attack test showed `casesOn` gets through. Its second design (hidden definition) was correct about opacity but didn't compile.

### 2026-10-22: Claude Code (Opus 5.5): generic algorithm design and the `ExtMem` class
- Asked for: my proposal to make the algorithm generic was evaluated; then the `ExtMem` class signatures.
- AI produced or changed:
  - Evaluated my design (algorithm code generic over `[Monad m] [ExtMem m S]`). Agreed it closes both the `casesOn` and `.ret` leaks through typing alone; pointed out that generic code can't prove termination without size facts (two options recorded in `CLAUDE.md` → Open) and a few smaller points (instance must live in `Stream.lean`; B and M placement; dictionary-passing overhead).
  - Generated `ExtCC/ExtMem.lean`: class `ExtMem m S` with `memSize`, `length`, `sortBy`, `map`, `filter`, `split`, `append`, `mergeJoin` (left outer join, unique right keys), `load` (requires `length s ≤ memSize`), `store`. Signatures only, no instances. Added it to `ExtCC.lean`.
  - Checked in a scratch file that generic code using the class compiles, and that it cannot case on an abstract stream.
  - Updated `CLAUDE.md`: confirmed decision, termination question, layout, status.
- What I changed or verified: *(to fill in: review each signature)*
- AI got right / wrong:
  - **Oversight:** Claude spent several attempts making `DiskStream` itself opaque (private constructor, hidden definition, then a proposed metaprogramming check) and never considered abstracting over the stream type, the standard approach. I proposed the generic design; it's simpler, enforced by the type checker, and also closes the `.ret` leak that Claude's options would have needed separate machinery for.

### 2026-10-22: Claude Code (Opus 5.5): test library
- Asked for: tests in the actual codebase, not only in Claude's scratchpad.
- AI produced or changed:
  - Generated `ExtCCTest/Stream.lean`: `#guard_msgs` tests that reading or forging a `DiskStream` from outside fails (private field, `s.1`, constructor match, forging with `⟨l⟩`, `contents` in executable code, `unfold contents`, `DiskStream.rec`), that `length_eq` works with `simp`, and a test documenting that `DiskStream.casesOn` still compiles (the known hole).
  - Generated `ExtCCTest/ExtMem.lean`: positive tests that generic code compiles against `ExtMem` (including the base-case `load` shape), and negative tests that generic code can't apply `DiskStream.casesOn` or `TimeM.ret` (type mismatches).
  - `lakefile.toml`: added the `ExtCCTest` library and `testDriver`, so `lake test` runs them; turned off the private-module linter for test files only.
  - Checked that breaking one expected message makes `lake test` fail, then reverted it.
  - Updated `CLAUDE.md`: `lake test` command, tests-in-repo rule, layout.
- What I changed or verified: *(to fill in)*
- AI got right / wrong:
  - Earlier, Claude reported the `casesOn` hole from a scratchpad file it later overwrote, so nothing backed the claim until I asked for tests in the repo. This entry recreates those checks.

### 2026-10-22: Claude Code (Opus 5.5): revise `ExtMem` signatures
- Asked for: my answers to the class-review points. I made `m` an `outParam` myself. I asked for: stable `sortBy`, combined `filterMap`, size facts rather than fuel, `memSize` positive. I disagreed that `mergeJoin`'s preconditions could stay out of its type (still open).
- AI produced or changed:
  - `ExtCC/ExtMem.lean` (revised): added `memSize_pos`; `sortBy` documented as stable; replaced `map`/`filter` with `filterMap`; every stream-producing operation (and `load`) now returns a subtype with its length fact (`sortBy` =, `filterMap` ≤, `split` = ⌊n/2⌋ and n − ⌊n/2⌋, `append` = sum, `mergeJoin` = length of first input, `load`/`store` =). `mergeJoin` marked open.
  - `ExtCCTest/ExtMem.lean` (revised): updated to the new signatures (my `outParam` change had broken `memSize m S` in a test); added `halveToFit`, a generic split-recurse-append function whose `termination_by` goes through using `split`'s size facts and `memSize_pos`.
  - `CLAUDE.md`: recorded the decisions; replaced the termination question with the `mergeJoin` question; corrected the termination note from "E > M ≥ 2" to "E > M ≥ 1" (M ≥ 1 suffices).
- What I changed or verified: *(to fill in)*
- AI got right / wrong:
  - **Missed:** Claude said leaving `mergeJoin`'s preconditions to its spec was "fine". I pointed out that the proof model (a lookup) and the device (a real merge) would disagree on unsorted input, so a missing sort could pass every proof but fail on the device.
  - Claude also hadn't noticed that M ≥ 1 is needed for termination until I raised `memSize` positivity.

### 2026-10-22: Claude Code (Opus 5.5): sortedness predicate for `mergeJoin`
- Asked for: my design (an abstract `isSortedBy` predicate that `sortBy` produces and `mergeJoin` consumes) evaluated, then implemented.
- AI produced or changed:
  - Evaluated it: agreed it enforces "sort before join" at build time. Pointed out that it doesn't cover `mergeJoin`'s distinct-right-keys precondition (which generic code can't prove) and suggested **first-match semantics** to remove that precondition; I accepted. Noted that sortedness isn't preserved through other operations (fine for CC, since RL sorts right before each join).
  - `ExtCC/ExtMem.lean` (revised): added `isSortedBy`; `sortBy` returns `isSortedBy key t ∧ length t = length s`; `mergeJoin` takes `ha`/`hb` sortedness proofs and is documented with first-match semantics.
  - `ExtCCTest/ExtMem.lean`: added `relabelShape` (accepted: sort both, then join) and three rejected cases with pinned errors: `joinUnsorted` (no proof available), `joinWrongStream` (proof about another stream), `joinWrongKey` (sorted by `fst`, joined on `snd`).
  - `CLAUDE.md`: recorded both decisions; removed the open `mergeJoin` question; updated test descriptions.
- What I changed or verified: *(to fill in)*
- AI got right / wrong: *(to fill in)*

### 2026-10-22: Claude Code (Opus 5.5): relabeling prototype
- Asked for: the relabeling prototype.
- AI produced or changed:
  - Read Section 3.2 of the paper (via `pdftotext`) to match the definition of RL and its 4-step implementation.
  - Generated `ExtCC/Relabel.lean`: `relabelSnd`, `relabelFst` (the join step for each component) and `relabel F I : m {J // length J = length I}`, written generically against `ExtMem`. Steps follow Section 3.2: sort F by child; sort I by second component; join; sort by first component; join again (sorted F reused). The length fact is proved by `omega` from the operations' size facts. File is `@[expose]` so later proofs in other files can unfold it. Added to `ExtCC.lean`.
  - Updated `CLAUDE.md` (layout, status).
- What I changed or verified: *(to fill in: check the steps against Section 3.2; check relabelSnd/relabelFst keep (parent, child) orientation)*
- AI got right / wrong: *(to fill in)*
- Not yet tested on any data: there is no `ExtMem` instance yet.

### 2026-10-23: Claude Code (Opus 5.5): list test instance and relabeling tests
- Asked for: a test instance so `relabel` can run; save my Section 3.2 screenshot for the report.
- AI produced or changed:
  - Saved the screenshot as `docs/figures/paper-sec3.2-relabeling.png` and started `docs/report-notes.md` (list of material for reports).
  - Generated `ExtCCTest/ListInstance.lean`: `TestStream M α` (structure wrapping a list) and `instance [NeZero M] : ExtMem Id (TestStream M)`. `isSortedBy` = keys pairwise non-decreasing; `sortBy` = `List.mergeSort` with proofs from `List.pairwise_mergeSort` / `List.length_mergeSort`; `filterMap`, `split` (take/drop), `append` with length proofs; `mergeJoin` = map with `find?` (first match); `load`/`store` trivial. No `sorry`. Sanity `#guard`s: `sortBy` is stable; `split` lengths.
  - Generated `ExtCCTest/Relabel.lean`: `runRelabel` and six `#guard` tests (expected outputs worked out by hand from RL's definition, compared with `isPerm`): both/one/no endpoints relabeled; a root keeps its label; empty F; empty I; step-5 pointer jumping preserves (parent, child) orientation; first match with duplicate parents.
  - Hit a module-system issue: `#guard` couldn't run `relabel` ("Could not find native implementation of … relabelSnd"). Fixed by adding `meta import ExtCC.Relabel`. Checked that a wrong expected output makes `lake test` fail, then reverted it.
  - Updated `CLAUDE.md` (layout, `meta import` note, status).
- What I changed or verified: I reviewed the code and checked the expected outputs in test cases by hand, also adding additional test cases
- AI got right / wrong:
  - **Overclaimed:** when I reordered F in a test, Claude said it "checks that step 1's sort really happens." It doesn't: the types already force the sort, and the test instance's lookup-based `mergeJoin` gives the same result on unsorted input. Claude corrected this when I asked whether I should have kept F sorted.

