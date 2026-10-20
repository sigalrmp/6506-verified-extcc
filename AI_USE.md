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
