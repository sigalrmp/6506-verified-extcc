module

public import ExtCC.Contract
public import ExtCC.Relabel
public import ExtCC.Stream

/-!
# I/O bounds on the proof model

Upper bounds on the I/O cost (`time`) of the algorithm's building blocks, on the proof
model `ModelStream P C` with any costs `C` that stay within machine `P`'s budget
(`WithinBudget P C`, an explicit hypothesis). Constants are explicit: each bound is the
sum of the budgets of the operations the code performs.

Each proof has two steps: `simp` computes the exact cost (CSLib's `time_bind` splits the
code into its operations, and the `ModelStream.time_*` / `length_ret_*` lemmas price
each one), then each operation's cost is bounded by its budget (`WithinBudget`) and
`omega` adds them up, treating each scan and sort as an opaque number.
-/

public section

namespace ExtCC

/-- **I/O cost of relabeling** (Lemma 3.4, with explicit constants). `relabel F I` sorts F
once and I twice, and does two merge-joins of I against F, each reading I and F and
writing a stream of |I| edges:

time ≤ sort(|F|) + 2·sort(|I|) + 2·(2·scan(|I|) + scan(|F|)).

The paper's O(sort(|I|) + sort(|F|)) follows, since a scan costs at most a sort. -/
theorem time_relabel_le {P : Machine} {C : Costs} (hC : WithinBudget P C)
    (F I : ModelStream P C (Nat × Nat)) :
    (relabel F I).time ≤
      P.sort (ExtMem.length F) + 2 * P.sort (ExtMem.length I) +
        2 * (2 * P.scan (ExtMem.length I) + P.scan (ExtMem.length F)) := by
  simp only [relabel, Cslib.Algorithms.Lean.TimeM.time_bind,
    Cslib.Algorithms.Lean.TimeM.time_pure, ModelStream.time_sortBy,
    ModelStream.time_mergeJoin, ModelStream.length_ret_sortBy,
    ModelStream.length_ret_mergeJoin]
  have hF := hC.sortBy (ExtMem.length F) (ExtMem.length F)
  have hI := hC.sortBy (ExtMem.length I) (ExtMem.length I)
  have hJ := hC.mergeJoin (ExtMem.length I) (ExtMem.length F) (ExtMem.length I)
  simp only [budget] at hF hI hJ
  omega

/-- **I/O cost of contraction** (Lemma 3.5, with explicit constants). `contract F E`
relabels E by F, then drops loops in one `filterMap`, which reads |E| edges and writes at
most |E| (`length_ret_filterMap_le`, with `scan_mono`):

time ≤ [relabel's bound with I = E] + 2·scan(|E|). -/
theorem time_contract_le {P : Machine} {C : Costs} (hC : WithinBudget P C)
    (F E : ModelStream P C (Nat × Nat)) :
    (contract F E).time ≤
      P.sort (ExtMem.length F) + 2 * P.sort (ExtMem.length E) +
        2 * (2 * P.scan (ExtMem.length E) + P.scan (ExtMem.length F)) +
        2 * P.scan (ExtMem.length E) := by
  -- `relabel`'s output has |E| edges; the filter's output has at most that many.
  have hR : ExtMem.length (relabel F E).ret.1 = ExtMem.length E := (relabel F E).ret.2
  have hG := ModelStream.length_ret_filterMap_le dropLoop (relabel F E).ret.1
  simp only [contract, Cslib.Algorithms.Lean.TimeM.time_bind,
    Cslib.Algorithms.Lean.TimeM.time_pure, ModelStream.time_filterMap]
  have hrel := time_relabel_le hC F E
  have hfil := hC.filterMap (ExtMem.length (relabel F E).ret.1)
    (ExtMem.length (ExtMem.filterMap dropLoop (relabel F E).ret.1).ret.1)
  simp only [budget] at hfil
  have hout := P.scan_mono (hG.trans_eq hR)
  have hin := congrArg P.scan hR
  omega

end ExtCC
