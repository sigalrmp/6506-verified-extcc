# Final report style

Rules for drafting the final report, collected from Sigal's corrections to earlier reports. Read this before drafting any report text, and add to it whenever Sigal corrects something that should hold for the rest of the report.

The final report is a paper, not a progress report, and it is also unlike the mid-term report. Sigal writes much of it; Claude drafts parts on request.

1. **Write it as a paper.**
   - Use full prose paragraphs, with more detail and elaboration than a progress report.
   - Focus on motivation: why each design choice and proof step has the shape it does, and what it buys.
   - Don't copy the progress or mid-term reports' format (status lines, lead-phrase bullets).
2. **Don't claim authorship of the work.** State results impersonally: "X is proved", "relabeling is proved to compute RL(F, I)", "the tests check…". Never write "I proved", "I implemented" or "I wrote", since Claude generated most of the code and proofs. Use "I" only for what Sigal actually did: decisions, realizations, reviews, and the AI-use appendix and reflection. "We" is fine occasionally.
3. **Write math in LaTeX dollars:** $M$, $G'$, $2^{18}$, $\mathrm{CC}(G_1)$. Never write math as plain text.
4. **Be technical but readable.**
   - Use the technical terms and notation (idempotent, endpoints, $G'$, lemma numbers), since the reader knows the area. Don't simplify the content into lay terms.
   - Don't pack it either. Make one main claim per sentence, and avoid long semicolon chains and parentheticals stacked inside sentences.
5. **State things directly, not through meta-descriptions.** Write "a star forest is a list of arcs in which…", not "the definition has two parts: …".
6. **Tie claims to the code.** Name the Lean definition or theorem in backticks (`IsStarForest`, `cc_starForest`, `time_cc_le_affine`), so readers, and the instructors at the code meeting, can find it. Avoid vague references like "the definition".
7. **Report only numbers from actual runs.**
   - Label interpretations that weren't measured as such.
   - Give the scope of every claim: if something holds only for some runs, say which.
   - Reread a draft for statements that contradict each other before handing it over.
8. **When a style correction comes up, iterate on one paragraph first.** Revise only the paragraph Sigal pointed to, get their OK on it, and only then apply the style to the rest.
