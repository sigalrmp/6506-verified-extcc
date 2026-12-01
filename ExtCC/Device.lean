module

public import ExtCC.Cost
import Std.Tactic.Do

/-!
# The simulated block device

`DevStream P α` is a stream on a simulated block device for machine `P`: an array of
blocks of `P.B` records of type `α`, all full except a nonempty last one (`WellFormed`).
Its `ExtMem` instance, which runs algorithm code on it, is in `ExtCC/Device/Instance.lean`.
It is for benchmarks and is not proved lawful; its tests check it against the laws in
`ExtCC/Laws.lean` and the charges in `ExtCC/Cost.lean`.

`DevM` runs device code and counts block reads and writes, the records held in device
buffers with their peak, and the blocks a merge-join skipped (`DevStats`). Only the
private helpers `readRaw`, `writeBlock`, `Writer.push`, `Writer.close`, `hold`/`release`,
and `mergeJoinBlocks` update the counts, and every operation reads and writes stream data
only through them, one block at a time. `peak` counts records in device buffers only;
lists returned by `load` or passed to `store`, the base case's in-memory work, and the
sorted copy that run formation makes of its buffer (`writeRun`) are not counted. So for
the sort, `peak` is the memory of an in-place in-memory sort; this implementation holds up
to about 2M records during run formation.

Each stream carries a proof that it is well formed. For every operation (and `ofList`,
which is `store`), the proof comes from a lemma about every successful run of the
operation's loop, attached to the loop's result by `withSpec`; so does `load`'s exact
length. Only the test-only `ofBlocks`, which takes arbitrary blocks, checks at run time
(`build`, throwing `DevError.malformed`).
-/

public section

namespace ExtCC

/-- What a device run has done so far. -/
structure DevStats where
  /-- Blocks read. -/
  reads : Nat := 0
  /-- Blocks written. -/
  writes : Nat := 0
  /-- Records currently held in device buffers (blocks read in, writer buffers, sort
  runs). -/
  held : Nat := 0
  /-- The largest `held` has been. -/
  peak : Nat := 0
  /-- Blocks of a merge-join's `bs` input that were never read, because `as` was used up
  (or empty) first. Not transfers: the charge pays for a full scan of `bs`, and this
  records how much of it the device didn't do. -/
  skips : Nat := 0
deriving Repr, DecidableEq, Inhabited

/-- A failed runtime check on the device. -/
inductive DevError where
  /-- Operation `op` built blocks with these sizes, which are not a well-formed stream of
  `len` records. -/
  | malformed (op : String) (len : Nat) (blockSizes : List Nat)
  /-- Releasing `released` records while only `held` are held (a bookkeeping error). -/
  | overRelease (held released : Nat)
deriving Repr, DecidableEq

/-- Device computations: they count block transfers and buffered records, and may throw a
`DevError`. -/
abbrev DevM := EStateM DevError DevStats

/-- Run a device computation from zero counts: its result (or error) and the counts. -/
def DevM.measure {α : Type} (x : DevM α) : Except DevError α × DevStats :=
  match x.run {} with
  | .ok a s => (.ok a, s)
  | .error e s => (.error e, s)

/-- `blocks` hold `n` records in blocks of `P.B`: there are `⌈n/B⌉` blocks, and block `i`
holds `min B (n − B·i)` records, so all are full but a nonempty last one.
Exposed for the `Decidable` instance. -/
@[expose] def WellFormed (P : Machine) {α : Type} (blocks : Array (Array α)) (n : Nat) : Prop :=
  blocks.size = n ⌈/⌉ P.B ∧ ∀ i (h : i < blocks.size), blocks[i].size = min P.B (n - P.B * i)

instance {P : Machine} {α : Type} (blocks : Array (Array α)) (n : Nat) :
    Decidable (WellFormed P blocks n) := by
  unfold WellFormed; infer_instance

/-- No blocks hold no records. -/
theorem wellFormed_empty {P : Machine} {α : Type} : WellFormed P (#[] : Array (Array α)) 0 := by
  refine ⟨?_, fun i h => absurd h (by simp)⟩
  simp

/-- One step of the block structure: n > 0 records take one more block than n − B. -/
private theorem ceilDiv_sub {B n : Nat} (hB : 0 < B) (hn : 0 < n) :
    n ⌈/⌉ B = (n - B) ⌈/⌉ B + 1 := by
  simp only [Nat.ceilDiv_eq_add_pred_div]
  by_cases h : B ≤ n
  · have : n + B - 1 = (n - 1) + B := by omega
    rw [this, Nat.add_div_right _ hB]
    congr 2; omega
  · have h1 : (n + B - 1) / B = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    have h2 : (n - B + B - 1) / B = 0 := Nat.div_eq_of_lt (by omega)
    omega

/-- Block sizes with the shape `WellFormed` describes sum to `n`. By induction on `n`: the
first block holds `min B n`, and the rest have the shape for `n − B`. -/
private theorem sum_of_shape {B : Nat} (hB : 0 < B) :
    ∀ (n : Nat) (L : List Nat), L.length = n ⌈/⌉ B →
      (∀ i (h : i < L.length), L[i] = min B (n - B * i)) → L.sum = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro L hlen hsize
    cases L with
    | nil =>
      simp only [List.length_nil, Nat.ceilDiv_eq_add_pred_div] at hlen
      have := (Nat.div_eq_zero_iff_lt hB).mp hlen.symm
      simp; omega
    | cons x L =>
      have hn : 0 < n := by
        rcases Nat.eq_zero_or_pos n with h | h
        · subst h; simp at hlen
        · exact h
      have hx : x = min B n := by
        have h0 := hsize 0 (by simp)
        rwa [List.getElem_cons_zero, Nat.mul_zero, Nat.sub_zero] at h0
      have hlen' : L.length = (n - B) ⌈/⌉ B := by
        simp only [List.length_cons] at hlen; rw [ceilDiv_sub hB hn] at hlen; omega
      have hsize' : ∀ i (h : i < L.length), L[i] = min B (n - B - B * i) := by
        intro i h
        have := hsize (i + 1) (by simp; omega)
        simp only [List.getElem_cons_succ] at this
        rw [this, Nat.mul_succ, Nat.add_comm, Nat.sub_sub]
      have := ih (n - B) (by omega) L hlen' hsize'
      simp only [List.sum_cons]; omega

/-- A well-formed array of blocks holds `n` records in all. -/
theorem WellFormed.sum_size {P : Machine} {α : Type} {blocks : Array (Array α)} {n : Nat}
    (h : WellFormed P blocks n) : (blocks.toList.map Array.size).sum = n := by
  refine sum_of_shape P.B_pos n _ (by simpa using h.1) fun i hi => ?_
  simp only [List.getElem_map, Array.getElem_toList]
  exact h.2 i (by simpa using hi)

/-- A stream on the device of machine `P`. The constructor and fields are private: other
code makes and reads device streams only through the operations in this file. -/
structure DevStream (P : Machine) (α : Type) where
  private mk ::
  private blocks : Array (Array α)
  private len : Nat
  private wf : WellFormed P blocks len

namespace DevStream

variable {P : Machine} {α β : Type}

/-- The number of records. Free (metadata). -/
def length (s : DevStream P α) : Nat := s.len

/-- Decides `WellFormed` on the stream's blocks. -/
def wellFormed (s : DevStream P α) : Bool := decide (WellFormed P s.blocks s.len)

/-- `wellFormed` always holds, by `wf`. -/
theorem wellFormed_eq_true (s : DevStream P α) : s.wellFormed = true := decide_eq_true s.wf

/-- The empty stream. -/
def empty : DevStream P α := ⟨#[], 0, wellFormed_empty⟩

/-- The stream with these blocks and length, if `WellFormed` holds (decided at run time);
otherwise throws `DevError.malformed`. For `ofBlocks`, which takes arbitrary blocks. -/
private def build (op : String) (blocks : Array (Array α)) (n : Nat) :
    DevM {t : DevStream P α // t.length = n} :=
  if h : WellFormed P blocks n then pure ⟨⟨blocks, n, h⟩, rfl⟩
  else throw (.malformed op n (blocks.toList.map Array.size))

/-- `n` more records are held in device buffers. -/
private def hold (n : Nat) : DevM Unit :=
  modify fun st => { st with held := st.held + n, peak := max st.peak (st.held + n) }

/-- `n` records are no longer held. Throws `DevError.overRelease` if fewer are held. -/
private def release (n : Nat) : DevM Unit := do
  let st ← get
  if n ≤ st.held then set { st with held := st.held - n }
  else throw (.overRelease st.held n)

/-- Read block `i` of `blocks` into memory: one read, and the block is held until the
caller releases it. -/
private def readRaw (blocks : Array (Array α)) (i : Nat) (h : i < blocks.size) :
    DevM (Array α) := do
  modify fun st => { st with reads := st.reads + 1 }
  let blk := blocks[i]
  hold blk.size
  pure blk

/-- Read block `i` of `s` (see `readRaw`). -/
private def readBlock (s : DevStream P α) (i : Nat) (h : i < s.blocks.size) :
    DevM (Array α) :=
  readRaw s.blocks i h

/-- A stream being written: the blocks written, the current block (in memory until it
fills), and the number of records pushed. -/
private structure Writer (α : Type) where
  done : Array (Array α)
  buf : Array α
  count : Nat

private def Writer.empty (B : Nat) : Writer α := ⟨#[], Array.mkEmpty B, 0⟩

/-- Write a block, counting one write. -/
private def writeBlock (done : Array (Array α)) (blk : Array α) : DevM (Array (Array α)) := do
  modify fun st => { st with writes := st.writes + 1 }
  pure (done.push blk)

/-- Copy a record into the current block (held); once it holds `B` records, write and
release it. -/
private def Writer.push (B : Nat) (w : Writer α) (a : α) : DevM (Writer α) := do
  let ⟨done, buf, count⟩ := w
  hold 1
  let buf := buf.push a
  if buf.size < B then
    pure ⟨done, buf, count + 1⟩
  else
    let done ← writeBlock done buf
    release buf.size
    pure ⟨done, Array.mkEmpty B, count + 1⟩

/-- Write and release the last, partial block if there is one; return all the blocks. -/
private def Writer.close (w : Writer α) : DevM (Array (Array α)) := do
  let ⟨done, buf, _⟩ := w
  if buf.size == 0 then pure done
  else
    let done ← writeBlock done buf
    release buf.size
    pure done

/-! ### Well-formedness, proved

For an operation proved well formed, a lemma says that every successful run of its loop
returns well-formed blocks, and `withSpec` attaches that fact to the loop's result, so the
operation builds its stream from the proof rather than through `build`'s check. The lemmas
are Hoare triples proved with `mvcgen` (`Std.Do`), turned into statements about runs by
`EStateM.of_wp_run_eq`. They allow runs that throw (partial correctness): a run that fails
returns no stream. -/

section WellFormedProofs
open Std.Do
set_option linter.deprecated.syntax false

/-- `x`, with a fact `P` attached to its result; `h` proves `P` after every successful run.
The state passes through unchanged, so this counts, and throws, exactly as `x` does. -/
private def withSpec {α : Type} {P : α → Prop} (x : DevM α)
    (h : ∀ st a st', x.run st = .ok a st' → P a) : DevM {a // P a} :=
  fun st => match hx : x st with
  | .ok a st' => .ok ⟨a, h st a st' hx⟩ st'
  | .error e st' => .error e st'

/-- A writer's shape: every written block holds `B` records, the current block fewer, and
`count` records were pushed in all. -/
private def Writer.Inv (B : Nat) (w : Writer α) : Prop :=
  (∀ b ∈ w.done, b.size = B) ∧ w.buf.size < B ∧ w.done.size * B + w.buf.size = w.count

private theorem Writer.inv_empty {B : Nat} (hB : 0 < B) : (Writer.empty B : Writer α).Inv B := by
  simp [Writer.empty, Writer.Inv, hB]

private theorem Writer.count_empty (B : Nat) : (Writer.empty B : Writer α).count = 0 := rfl

/-- `push` keeps the shape and counts one record. -/
@[spec] private theorem Writer.push_spec (B : Nat) (w : Writer α) (a : α) :
    ⦃⌜w.Inv B⌝⦄ w.push B a
    ⦃post⟨fun w' => ⌜w'.Inv B ∧ w'.count = w.count + 1⌝, fun _ => ⌜True⌝⟩⦄ := by
  mvcgen [Writer.push, hold, release, writeBlock]
  all_goals simp_all [Writer.Inv]
  all_goals grind

/-- `d` full blocks hold `d·B` records. -/
private theorem wellFormed_full (P : Machine) (done : Array (Array α))
    (hd : ∀ b ∈ done, b.size = P.B) : WellFormed P done (done.size * P.B) := by
  have hB := P.B_pos
  refine ⟨?_, fun i hi => ?_⟩
  · rw [Nat.ceilDiv_eq_add_pred_div]
    refine (Nat.div_eq_of_lt_le (by omega) ?_).symm
    rw [Nat.add_mul]
    omega
  · have hle : (i + 1) * P.B ≤ done.size * P.B := Nat.mul_le_mul_right _ hi
    rw [hd _ (Array.getElem_mem hi), Nat.add_mul, Nat.mul_comm i] at *
    omega

/-- `d` full blocks and a nonempty partial one hold `d·B + r` records. -/
private theorem wellFormed_full_push (P : Machine) (done : Array (Array α)) (buf : Array α)
    (hd : ∀ b ∈ done, b.size = P.B) (h0 : 0 < buf.size) (hB : buf.size < P.B) :
    WellFormed P (done.push buf) (done.size * P.B + buf.size) := by
  refine ⟨?_, fun i hi => ?_⟩
  · rw [Nat.ceilDiv_eq_add_pred_div, Array.size_push]
    refine (Nat.div_eq_of_lt_le ?_ ?_).symm <;> simp only [Nat.add_mul] <;> omega
  · rw [Array.size_push] at hi
    rw [Array.getElem_push]
    split
    · rename_i h
      have hle : (i + 1) * P.B ≤ done.size * P.B := Nat.mul_le_mul_right _ h
      rw [hd _ (Array.getElem_mem h)]
      rw [Nat.add_mul, Nat.mul_comm i] at hle
      omega
    · have : i = done.size := by omega
      subst this
      rw [Nat.mul_comm P.B]
      omega

/-- Closing a writer gives a well-formed stream of `count` records, if the writer has the
shape for the machine's block size. -/
@[spec] private theorem Writer.close_spec (w : Writer α) :
    ⦃⌜True⌝⦄ w.close
    ⦃post⟨fun blocks => ⌜∀ P : Machine, w.Inv P.B → WellFormed P blocks w.count⌝,
      fun _ => ⌜True⌝⟩⦄ := by
  mvcgen [Writer.close, writeBlock, release]
  case vc1.isTrue hz _ =>
    rintro P ⟨hd, -, hc⟩
    have : w.buf.size = 0 := by simpa using hz
    rw [← hc, this, Nat.add_zero]
    exact wellFormed_full P _ hd
  case vc2.isFalse.isTrue hz _ _ _ =>
    rintro P ⟨hd, hb, hc⟩
    rw [← hc]
    exact wellFormed_full_push P _ _ hd (Nat.pos_of_ne_zero (by simpa using hz)) hb

end WellFormedProofs

/-! ### The operations' loops

Each reads every block of its inputs once, releasing it when done, and writes each output
through a `Writer`: ⌈n/B⌉ transfers per stream of n records, the operation's charge in
`ExtCC/Cost.lean`. In memory: one input block and one block per output. -/

section WellFormedProofs
open Std.Do
set_option linter.deprecated.syntax false

/-- The number of records in the blocks at indices `is` (an index out of range counts 0). -/
private def sizesAt (blocks : Array (Array α)) (is : List Nat) : Nat :=
  (is.map fun i => (blocks[i]?.map Array.size).getD 0).sum

private theorem sizesAt_nil (blocks : Array (Array α)) : sizesAt blocks [] = 0 := rfl

private theorem sizesAt_append_single (blocks : Array (Array α)) (is : List Nat) (i : Nat)
    (h : i < blocks.size) : sizesAt blocks (is ++ [i]) = sizesAt blocks is + blocks[i].size := by
  simp [sizesAt, h]

private theorem sizesAt_range_list (L : List (Array α)) :
    ((List.range L.length).map fun i => (L[i]?.map Array.size).getD 0).sum =
      (L.map Array.size).sum := by
  induction L with
  | nil => simp
  | cons x L ih => simp [List.range_succ_eq_map, Function.comp_def, ih]

/-- The indices a loop over `[0:n]` visits. -/
private theorem range_toList (n : Nat) : [:n].toList = List.range n := by
  simp [Std.Legacy.Range.toList, List.range_eq_range']

/-- Over all the blocks of a well-formed stream (as a loop over `[0:size]` visits them):
its length. -/
private theorem sizesAt_all {blocks : Array (Array α)} {n : Nat} (h : WellFormed P blocks n) :
    sizesAt blocks [:blocks.size].toList = n := by
  rw [← h.sum_size, range_toList, sizesAt]
  simpa using sizesAt_range_list blocks.toList

/-- An index a loop over `[0:n]` is at is below `n`. -/
private theorem lt_of_range_eq {n cur : Nat} {pref suff : List Nat}
    (h : [:n].toList = pref ++ cur :: suff) : cur < n := by
  have : cur ∈ [:n].toList := by rw [h]; simp
  simpa [range_toList] using this

end WellFormedProofs

/-- The blocks of the records kept, and how many were kept. -/
private def filterMapBlocks (f : α → Option β) (s : DevStream P α) :
    DevM (Array (Array β) × Nat) := do
  let mut w := Writer.empty P.B
  for h : i in [0:s.blocks.size] do
    let blk ← readBlock s i h.upper
    for a in blk do
      if let some b := f a then
        w ← w.push P.B b
    release blk.size
  let n := w.count
  let blocks ← w.close
  pure (blocks, n)

/-- The blocks of the first `⌊n/2⌋` records, and of the rest. -/
private def splitBlocks (s : DevStream P α) : DevM (Array (Array α) × Array (Array α)) := do
  let half := s.len / 2
  let mut w₁ := Writer.empty P.B
  let mut w₂ := Writer.empty P.B
  for h : i in [0:s.blocks.size] do
    let blk ← readBlock s i h.upper
    for a in blk do
      if w₁.count < half then
        w₁ ← w₁.push P.B a
      else
        w₂ ← w₂.push P.B a
    release blk.size
  let b₁ ← w₁.close
  let b₂ ← w₂.close
  pure (b₁, b₂)

section WellFormedProofs
open Std.Do
set_option linter.deprecated.syntax false

/-- A successful run of `filterMapBlocks f s` returns a well-formed stream of the records
kept, at most `s.length` of them: each record read pushes at most one. -/
private theorem filterMapBlocks_wellFormed (f : α → Option β) (s : DevStream P α)
    {st : DevStats} {r st'} (h : (filterMapBlocks f s).run st = .ok r st') :
    WellFormed P r.1 r.2 ∧ r.2 ≤ s.length := by
  refine EStateM.of_wp_run_eq h
    (fun | .ok r _ => WellFormed P r.1 r.2 ∧ r.2 ≤ s.length | .error .. => True) ?_
  mvcgen [filterMapBlocks, readBlock, readRaw, hold, release]
  case inv1 => exact post⟨fun (xs, w) =>
    ⌜Writer.Inv P.B w ∧ w.count ≤ sizesAt s.blocks xs.prefix⌝, fun _ => ⌜True⌝⟩
  case inv2 =>
    rename_i wo _ _ _ _ _
    exact post⟨fun (xs, w) => ⌜Writer.Inv P.B w ∧ w.count ≤ wo.count + xs.prefix.length⌝,
      fun _ => ⌜True⌝⟩
  all_goals (try have hlt := lt_of_range_eq ‹[:_].toList = _ ++ _ :: _›)
  all_goals simp_all +zetaDelta [sizesAt_nil, sizesAt_append_single, sizesAt_all s.wf,
    DevStream.length, Writer.inv_empty P.B_pos, Writer.count_empty]
  all_goals omega

/-- How `split` divides `n` records: the first writer stops at `⌊n/2⌋`, and the second
gets nothing until then. -/
private theorem split_counts {n c₁ c₂ : Nat} (hs : c₁ + c₂ = n) (hle : c₁ ≤ n / 2)
    (hz : c₁ < n / 2 → c₂ = 0) : c₁ = n / 2 ∧ c₂ = n - n / 2 := by
  omega

/-- A successful run of `splitBlocks s` returns well-formed streams of the first
`⌊n/2⌋` records and of the rest: records go to the first writer until it holds `⌊n/2⌋`. -/
private theorem splitBlocks_wellFormed (s : DevStream P α) {st : DevStats} {r st'}
    (h : (splitBlocks s).run st = .ok r st') :
    WellFormed P r.1 (s.length / 2) ∧ WellFormed P r.2 (s.length - s.length / 2) := by
  refine EStateM.of_wp_run_eq h
    (fun | .ok r _ => WellFormed P r.1 (s.length / 2) ∧
        WellFormed P r.2 (s.length - s.length / 2) | .error .. => True) ?_
  mvcgen [splitBlocks, readBlock, readRaw, hold, release]
  case inv1 => exact post⟨fun (xs, (w₁, w₂)) =>
    ⌜Writer.Inv P.B w₁ ∧ Writer.Inv P.B w₂ ∧
      w₁.count + w₂.count = sizesAt s.blocks xs.prefix ∧ w₁.count ≤ s.len / 2 ∧
      (w₁.count < s.len / 2 → w₂.count = 0)⌝, fun _ => ⌜True⌝⟩
  case inv2 =>
    rename_i wo _ _ _ _ _ _ _
    exact post⟨fun (xs, (w₁, w₂)) =>
      ⌜Writer.Inv P.B w₁ ∧ Writer.Inv P.B w₂ ∧
        w₁.count + w₂.count = wo.1.count + wo.2.count + xs.prefix.length ∧
        w₁.count ≤ s.len / 2 ∧ (w₁.count < s.len / 2 → w₂.count = 0)⌝, fun _ => ⌜True⌝⟩
  all_goals (try have hlt := lt_of_range_eq ‹[:_].toList = _ ++ _ :: _›)
  all_goals simp_all +zetaDelta [sizesAt_nil, sizesAt_append_single, sizesAt_all s.wf,
    DevStream.length, Writer.inv_empty P.B_pos, Writer.count_empty]
  all_goals try omega
  · rename_i hc h₁ h₂
    obtain ⟨i₁, i₂, hs, hle, hz⟩ := hc
    obtain ⟨e₁, e₂⟩ := split_counts hs hle hz
    exact ⟨e₁ ▸ h₁ P i₁, e₂ ▸ h₂ P i₂⟩

end WellFormedProofs

private def appendBlocks (s t : DevStream P α) : DevM (Array (Array α)) := do
  let mut w := Writer.empty P.B
  for h : i in [0:s.blocks.size] do
    let blk ← readBlock s i h.upper
    for a in blk do
      w ← w.push P.B a
    release blk.size
  for h : i in [0:t.blocks.size] do
    let blk ← readBlock t i h.upper
    for a in blk do
      w ← w.push P.B a
    release blk.size
  w.close

section WellFormedProofs
open Std.Do
set_option linter.deprecated.syntax false

/-- A successful run of `appendBlocks s t` returns a well-formed stream of
`s.length + t.length` records: each record of `s`, then of `t`, is pushed once. -/
private theorem appendBlocks_wellFormed (s t : DevStream P α) {st : DevStats} {blocks st'}
    (h : (appendBlocks s t).run st = .ok blocks st') :
    WellFormed P blocks (s.length + t.length) := by
  refine EStateM.of_wp_run_eq h
    (fun | .ok b _ => WellFormed P b (s.length + t.length) | .error .. => True) ?_
  mvcgen [appendBlocks, readBlock, readRaw, hold, release]
  case inv1 => exact post⟨fun (xs, w) => ⌜w.Inv P.B ∧ w.count = sizesAt s.blocks xs.prefix⌝,
    fun _ => ⌜True⌝⟩
  case inv2 =>
    rename_i wo _ _ _ _ _
    exact post⟨fun (xs, w) => ⌜w.Inv P.B ∧ w.count = wo.count + xs.prefix.length⌝,
      fun _ => ⌜True⌝⟩
  case inv3 => exact post⟨fun (xs, w) =>
    ⌜Writer.Inv P.B w ∧ w.count = s.length + sizesAt t.blocks xs.prefix⌝, fun _ => ⌜True⌝⟩
  case inv4 =>
    rename_i wo _ _ _ _ _
    exact post⟨fun (xs, w) => ⌜w.Inv P.B ∧ w.count = wo.count + xs.prefix.length⌝,
      fun _ => ⌜True⌝⟩
  all_goals (try have hlt := lt_of_range_eq ‹[:_].toList = _ ++ _ :: _›)
  all_goals simp_all +zetaDelta [sizesAt_nil, sizesAt_append_single, sizesAt_all s.wf,
    sizesAt_all t.wf, DevStream.length, Writer.inv_empty P.B_pos, Writer.count_empty]
  all_goals omega

end WellFormedProofs

private def storeBlocks (l : List α) : DevM (Array (Array α)) := do
  let mut w := Writer.empty (α := α) P.B
  for a in l do
    w ← w.push P.B a
  w.close

section WellFormedProofs
open Std.Do
set_option linter.deprecated.syntax false

/-- A successful run of `storeBlocks l` returns a well-formed stream of `l.length` records:
the writer pushes each record once. -/
private theorem storeBlocks_wellFormed (l : List α) {st : DevStats} {blocks st'}
    (h : (storeBlocks (P := P) l).run st = .ok blocks st') : WellFormed P blocks l.length := by
  refine EStateM.of_wp_run_eq h
    (fun | .ok b _ => WellFormed P b l.length | .error .. => True) ?_
  mvcgen [storeBlocks]
  case inv1 => exact post⟨fun (xs, w) => ⌜w.Inv P.B ∧ w.count = xs.prefix.length⌝,
    fun _ => ⌜True⌝⟩
  case vc4.pre => exact ⟨Writer.inv_empty P.B_pos, rfl⟩
  all_goals simp_all

end WellFormedProofs

/-- The records of `s`, read block by block. -/
private def loadBlocks (s : DevStream P α) : DevM (Array α) := do
  let mut acc : Array α := Array.mkEmpty s.len
  for h : i in [0:s.blocks.size] do
    let blk ← readBlock s i h.upper
    acc := acc ++ blk
    release blk.size
  pure acc

section WellFormedProofs
open Std.Do
set_option linter.deprecated.syntax false

/-- A successful run of `loadBlocks s` returns `s.length` records: each block's records are
appended once, and a well-formed stream's blocks hold `s.length` records in all. -/
private theorem loadBlocks_size (s : DevStream P α) {st : DevStats} {acc st'}
    (h : (loadBlocks s).run st = .ok acc st') : acc.size = s.length := by
  refine EStateM.of_wp_run_eq h (fun | .ok a _ => a.size = s.length | .error .. => True) ?_
  mvcgen [loadBlocks, readBlock, readRaw, hold, release]
  case inv1 => exact post⟨fun (xs, acc) => ⌜acc.size = sizesAt s.blocks xs.prefix⌝,
    fun _ => ⌜True⌝⟩
  all_goals (try have hlt := lt_of_range_eq ‹[:_].toList = _ ++ _ :: _›)
  all_goals simp_all +zetaDelta [sizesAt_nil, sizesAt_append_single, sizesAt_all s.wf,
    DevStream.length]

end WellFormedProofs

/-! ### External merge sort

Run formation reads `M` records at a time (`M/B` blocks), sorts them in memory with a
stable sort and writes them as a run. Each merge pass then merges up to `k` runs at a
time, holding one block per input run and one output block, and breaks ties in favour
of the earlier run, so the sort stays stable. Passes repeat until one run is left; a
group of one run is copied, so every pass reads and writes every block. A run is an
array of blocks; every run but the last holds a multiple of `M` records, so runs stay
block-aligned (`B ∣ M`). -/

/-- Sort the records in memory (stable) and write them as a run, `B` at a time, straight
from the buffer; then release the buffer. -/
private def writeRun (key : α → Nat) (buf : Array α) : DevM (Array (Array α)) := do
  let sorted := (buf.toList.mergeSort fun a b => decide (key a ≤ key b)).toArray
  let mut run : Array (Array α) := #[]
  for j in [0:sorted.size ⌈/⌉ P.B] do
    run ← writeBlock run (sorted.extract (j * P.B) ((j + 1) * P.B))
  release buf.size
  pure run

/-! ### The external merge sort's block layout

`WellFormed` depends only on the block sizes, which for `n` records are `shape B n`. The
sort's proof tracks the block sizes of all its runs, concatenated: run formation and each
merge pass keep them equal to `shape B n`, so the final concatenation is well formed. -/

/-- The block sizes of a well-formed stream of `n` records: `⌈n/B⌉` blocks, block `i`
holding `min B (n − B·i)`. -/
private def shape (B n : Nat) : List Nat := (List.range (n ⌈/⌉ B)).map fun i => min B (n - B * i)

private theorem wellFormed_iff_shape {P : Machine} {α : Type} (blocks : Array (Array α)) (n : Nat) :
    WellFormed P blocks n ↔ blocks.toList.map Array.size = shape P.B n := by
  constructor
  · rintro ⟨h1, h2⟩
    apply List.ext_getElem (by simp [shape, h1])
    intro i hi _
    simp [shape, h2 i (by simpa using hi)]
  · intro h
    have hlen := congrArg List.length h
    simp only [List.length_map, Array.length_toList, shape, List.length_range] at hlen
    refine ⟨hlen, fun i hi => ?_⟩
    have := List.getElem_of_eq h (by simpa using hi)
    simpa [shape] using this

private theorem shape_zero (B : Nat) : shape B 0 = [] := by simp [shape]

private theorem shape_cons {B n : Nat} (hB : 0 < B) (hn : 0 < n) :
    shape B n = min B n :: shape B (n - B) := by
  simp only [shape, ceilDiv_sub hB hn, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  apply List.map_congr_left
  intro a _
  simp only [Function.comp_apply, Nat.mul_succ]
  congr 1
  omega

private theorem shape_mul_add {B : Nat} (hB : 0 < B) (c x : Nat) :
    shape B (c * B + x) = List.replicate c B ++ shape B x := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [shape_cons hB (by rw [Nat.succ_mul]; omega), List.replicate_succ, List.cons_append]
    have h1 : min B ((c + 1) * B + x) = B := by rw [Nat.succ_mul]; omega
    have h2 : (c + 1) * B + x - B = c * B + x := by rw [Nat.succ_mul]; omega
    rw [h1, h2, ih]

private theorem sum_shape {B : Nat} (hB : 0 < B) (n : Nat) : (shape B n).sum = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [shape_zero]
    · rw [shape_cons hB hn, List.sum_cons, ih _ (by omega)]
      omega

private theorem pos_of_mem_shape {B n x : Nat} (hB : 0 < B) (h : x ∈ shape B n) : 0 < x := by
  simp only [shape, List.mem_map, List.mem_range] at h
  obtain ⟨i, hi, rfl⟩ := h
  rw [Nat.ceilDiv_eq_add_pred_div] at hi
  have : B * i < n := by
    by_contra hc
    have hm := Nat.mul_comm B i
    have : (n + B - 1) / B < i + 1 := (Nat.div_lt_iff_lt_mul hB).2 (by rw [Nat.succ_mul]; omega)
    omega
  omega

private theorem sum_replicate' (k B : Nat) : (List.replicate k B).sum = k * B := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.replicate_succ, List.sum_cons, ih, Nat.succ_mul]; omega

/-- A piece of a shape that is followed by more of it holds only full blocks. -/
private theorem eq_replicate_of_append_shape {B : Nat} (hB : 0 < B) :
    ∀ {n : Nat} {L₁ L₂ : List Nat}, L₁ ++ L₂ = shape B n → L₂ ≠ [] →
      L₁ = List.replicate L₁.length B := by
  intro n L₁
  induction L₁ generalizing n with
  | nil => simp
  | cons a L₁ ih =>
    intro L₂ h hL₂
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [shape_zero] at h
      · exact hn
    rw [shape_cons hB hn, List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    have := ih h hL₂
    have hnB : B < n := by
      by_contra hc
      rw [Nat.sub_eq_zero_of_le (by omega), shape_zero] at h
      exact hL₂ (List.append_eq_nil_iff.mp h).2
    rw [List.length_cons, List.replicate_succ, ← this, Nat.min_eq_left (by omega)]

/-- Re-blocking two consecutive pieces of a shape separately gives the shape of their
union. -/
private theorem shape_sum_append {B : Nat} (hB : 0 < B) {n : Nat} {L₀ L₁ L₂ L₃ : List Nat}
    (h : L₀ ++ L₁ ++ L₂ ++ L₃ = shape B n) :
    shape B L₁.sum ++ shape B L₂.sum = shape B (L₁.sum + L₂.sum) := by
  by_cases hL₂ : L₂ = []
  · simp [hL₂, shape_zero]
  · have h01 := eq_replicate_of_append_shape hB (L₁ := L₀ ++ L₁) (L₂ := L₂ ++ L₃)
      (by simpa using h) (by simp [hL₂])
    have := (List.append_eq_replicate_iff.mp h01).2.2
    rw [this, sum_replicate', ← Nat.add_zero (L₁.length * B), shape_mul_add hB, shape_zero,
      List.append_nil, Nat.add_zero, shape_mul_add hB]

/-- The concatenated block sizes of a list of runs. -/
private def flatSizes (runs : Array (Array (Array α))) : List Nat :=
  runs.toList.flatMap fun r => r.toList.map Array.size

private theorem flatSizes_push (runs : Array (Array (Array α))) (r : Array (Array α)) :
    flatSizes (runs.push r) = flatSizes runs ++ r.toList.map Array.size := by
  simp [flatSizes]

/-- The indices before `cur` in a loop over `[0:n]`. -/
private theorem range_eq_append_cons {n cur : Nat} {pref suff : List Nat}
    (h : List.range n = pref ++ cur :: suff) : pref = List.range cur := by
  have hlen : pref.length < n := by
    have := congrArg List.length h; simp at this; omega
  have hcur : cur = pref.length := by
    have := List.getElem_of_eq h (by simpa using hlen)
    simpa using this.symm
  subst hcur
  have := congrArg (List.take pref.length) h
  simpa [List.take_range, Nat.min_eq_left hlen.le] using this.symm

private theorem sizesAt_range (blocks : Array (Array α)) (k : Nat) :
    sizesAt blocks (List.range k) = ((blocks.toList.map Array.size).take k).sum := by
  induction k with
  | zero => simp [sizesAt]
  | succ k ih =>
    rw [List.range_succ, List.take_add_one, List.sum_append, ← ih]
    simp only [sizesAt, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, List.getElem?_map, Array.getElem?_toList]
    cases blocks[k]? <;> simp

/-- One block of run formation: adding the next block to the buffer keeps "the runs, then
the buffer, re-blocked" equal to the shape of the records read. -/
private theorem formRuns_step {B len : Nat} (hB : 0 < B) {Sh F : List Nat} {b cur : Nat}
    (hSh : Sh = shape B len) (hcur : cur < Sh.length)
    (hinv : F ++ shape B b = shape B (Sh.take cur).sum) :
    F ++ shape B (b + Sh[cur]) = shape B ((Sh.take cur).sum + Sh[cur]) := by
  have hsplit : Sh.take cur ++ [Sh[cur]] ++ Sh.drop (cur + 1) = shape B len := by
    rw [← hSh, List.append_assoc, List.singleton_append, List.cons_getElem_drop_succ,
      List.take_append_drop]
  -- the records read so far fill whole blocks, so re-blocking them changes nothing
  have hL₁ : shape B (Sh.take cur).sum = Sh.take cur := by
    have hrep := eq_replicate_of_append_shape hB (L₂ := [Sh[cur]'hcur] ++ Sh.drop (cur + 1))
      (by rw [← List.append_assoc]; exact hsplit) (List.cons_ne_nil _ _)
    rw [hrep, sum_replicate', ← Nat.add_zero (_ * B), shape_mul_add hB, shape_zero,
      List.append_nil]
  rw [hL₁] at hinv
  have hx := shape_sum_append hB (L₀ := []) (L₁ := Sh.take cur) (L₂ := [Sh[cur]'hcur])
    (L₃ := Sh.drop (cur + 1)) (by rw [List.nil_append]; exact hsplit)
  have hy := shape_sum_append hB (L₀ := F) (L₁ := shape B b) (L₂ := [Sh[cur]'hcur])
    (L₃ := Sh.drop (cur + 1)) (by rw [hinv]; exact hsplit)
  simp only [List.sum_singleton, sum_shape hB] at hx hy
  rw [← hx, ← hy, hL₁, ← hinv, List.append_assoc]

section WellFormedProofs
open Std.Do
set_option linter.deprecated.syntax false

set_option linter.flexible false in
/-- A run written from a buffer of `n` records has the block sizes of a well-formed stream
of `n` records. -/
@[spec] private theorem writeRun_spec (key : α → Nat) (buf : Array α) :
    ⦃⌜True⌝⦄ writeRun (P := P) key buf
    ⦃post⟨fun run => ⌜run.toList.map Array.size = shape P.B buf.size⌝, fun _ => ⌜True⌝⟩⦄ := by
  mvcgen [writeRun, writeBlock, release]
  case inv1 => exact post⟨fun (xs, run) => ⌜run.toList.map Array.size =
    xs.prefix.map fun j => min P.B (buf.size - P.B * j)⌝, fun _ => ⌜True⌝⟩
  all_goals simp_all +zetaDelta [range_toList, shape]
  all_goals rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm P.B]
  all_goals omega

end WellFormedProofs

/-- Run formation: the stream as sorted runs of `M` records (the last may be shorter). -/
private def formRuns (key : α → Nat) (s : DevStream P α) :
    DevM (Array (Array (Array α))) := do
  let mut runs : Array (Array (Array α)) := #[]
  let mut buf : Array α := Array.mkEmpty P.M
  for h : i in [0:s.blocks.size] do
    let blk ← readBlock s i h.upper
    buf := buf ++ blk
    if P.M ≤ buf.size then
      runs := runs.push (← writeRun (P := P) key buf)
      buf := Array.mkEmpty P.M
  if buf.size != 0 then
    runs := runs.push (← writeRun (P := P) key buf)
  pure runs

/-- `formRuns_step` at a loop's cursor: block `cur` comes after the blocks `pref`. -/
private theorem formRuns_step_at (s : DevStream P α) {F : List Nat} {b cur : Nat}
    {pref suff : List Nat} (hr : [:s.blocks.size].toList = pref ++ cur :: suff)
    (hinv : F ++ shape P.B b = shape P.B (sizesAt s.blocks pref)) :
    F ++ shape P.B (b + (s.blocks[cur]'(lt_of_range_eq hr)).size) =
      shape P.B (sizesAt s.blocks (pref ++ [cur])) := by
  have hcur := lt_of_range_eq hr
  have hpref := range_eq_append_cons (by rwa [range_toList] at hr)
  subst hpref
  have hSh := (wellFormed_iff_shape s.blocks s.len).mp s.wf
  rw [sizesAt_append_single _ _ _ hcur, sizesAt_range] at *
  have := formRuns_step P.B_pos hSh (cur := cur) (by simpa using hcur) hinv
  simpa using this

section WellFormedProofs
open Std.Do
set_option linter.deprecated.syntax false

set_option linter.flexible false in
/-- Run formation's runs, concatenated, have the block sizes of a well-formed stream of the
input's records. -/
@[spec] private theorem formRuns_spec (key : α → Nat) (s : DevStream P α) :
    ⦃⌜True⌝⦄ formRuns key s
    ⦃post⟨fun runs => ⌜(flatSizes runs) = shape P.B s.length⌝, fun _ => ⌜True⌝⟩⦄ := by
  have hSh := (wellFormed_iff_shape s.blocks s.len).mp s.wf
  mvcgen [formRuns, readBlock, readRaw, hold]
  case inv1 => exact post⟨fun (xs, (runs, buf)) =>
    ⌜(flatSizes runs ++ shape P.B buf.size) = shape P.B (sizesAt s.blocks xs.prefix)⌝,
    fun _ => ⌜True⌝⟩
  all_goals simp_all +zetaDelta [shape_zero, sizesAt_nil, sizesAt_all s.wf, DevStream.length,
    flatSizes]
  all_goals exact formRuns_step_at s ‹_› ‹_›

end WellFormedProofs

/-- One input run of a merge: its blocks, the next block to read, and the current block
(held) with the position of its next record. -/
private structure RunReader (α : Type) where
  run : Array (Array α)
  next : Nat
  blk : Array α
  pos : Nat

/-- The next record of a reader, if it has one in memory. -/
private def RunReader.head? (r : RunReader α) : Option α := r.blk[r.pos]?

/-- Advance a reader past its head; when its block is used up, release it and read the
run's next block. -/
private def RunReader.advance (r : RunReader α) : DevM (RunReader α) := do
  let r := { r with pos := r.pos + 1 }
  if r.pos < r.blk.size then pure r
  else
    release r.blk.size
    if h : r.next < r.run.size then
      let blk ← readRaw r.run r.next h
      pure ⟨r.run, r.next + 1, blk, 0⟩
    else
      pure ⟨r.run, r.next, #[], 0⟩

/-- The index of the reader whose head has the smallest key; on equal keys, the earliest
reader. -/
private def bestReader (key : α → Nat) (rs : Array (RunReader α)) :
    Option (Fin rs.size) := Id.run do
  let mut best : Option (Fin rs.size × Nat) := none
  for h : j in [0:rs.size] do
    if let some a := rs[j].head? then
      match best with
      | none => best := some (⟨j, h.upper⟩, key a)
      | some (_, kb) => if key a < kb then best := some (⟨j, h.upper⟩, key a)
  pure (best.map (·.1))

/-- A merge reader is consistent: its run's blocks are nonempty, and it is at its block's
end only once its run is used up. -/
private def RunReader.Good (r : RunReader α) : Prop :=
  (∀ b ∈ r.run, 0 < b.size) ∧ r.next ≤ r.run.size ∧ r.pos ≤ r.blk.size ∧
    (r.pos = r.blk.size → r.next = r.run.size)

/-- The records a reader has left: the rest of its current block and its unread blocks. -/
private def RunReader.rem (r : RunReader α) : Nat :=
  (r.blk.size - r.pos) + sizesAt r.run (List.range' r.next (r.run.size - r.next))

private theorem sizesAt_range'_succ (blocks : Array (Array α)) {n : Nat} (h : n < blocks.size) :
    sizesAt blocks (List.range' n (blocks.size - n)) =
      blocks[n].size + sizesAt blocks (List.range' (n + 1) (blocks.size - (n + 1))) := by
  have : blocks.size - n = (blocks.size - (n + 1)) + 1 := by omega
  rw [this, List.range'_succ]
  simp [sizesAt, h]

/-- A consistent reader with records left has a record in memory. -/
private theorem RunReader.pos_lt_of_rem {r : RunReader α} (hg : r.Good) (h : 0 < r.rem) :
    r.pos < r.blk.size := by
  obtain ⟨-, -, hle, hend⟩ := hg
  by_contra hc
  have he : r.pos = r.blk.size := by omega
  have := hend he
  simp [RunReader.rem, he, this, sizesAt] at h

section WellFormedProofs
open Std.Do
set_option linter.deprecated.syntax false

/-- Advancing a consistent reader that has a record in memory keeps it consistent and
uses up exactly one record. -/
@[spec] private theorem RunReader.advance_spec (r : RunReader α) :
    ⦃⌜r.Good ∧ r.pos < r.blk.size⌝⦄ r.advance
    ⦃post⟨fun r' => ⌜r'.Good ∧ r'.rem + 1 = r.rem⌝, fun _ => ⌜True⌝⟩⦄ := by
  mvcgen [RunReader.advance, release, readRaw, hold]
  case vc2.isFalse.isTrue.isTrue =>
    have hpre : r.Good ∧ r.pos < r.blk.size := by assumption
    obtain ⟨⟨hne, hnext, hle, hend⟩, hpos⟩ := hpre
    have hlt : r.next < r.run.size := by assumption
    have hnz : 0 < (r.run[r.next]'hlt).size := hne _ (Array.getElem_mem hlt)
    have hend' : ¬ r.pos + 1 < r.blk.size := by assumption
    simp +zetaDelta only [RunReader.Good, RunReader.rem, sizesAt_range'_succ _ hlt]
    refine ⟨⟨hne, by omega, Nat.zero_le _, fun h0 => absurd h0.symm (Nat.pos_iff_ne_zero.mp hnz)⟩,
      by omega⟩
  all_goals simp_all +zetaDelta [RunReader.Good, RunReader.rem, sizesAt_nil]
  all_goals omega

end WellFormedProofs

section WellFormedProofs
open Std.Do
set_option linter.deprecated.syntax false

/-- A fact proved by a Hoare triple about a pure computation holds of its value. -/
private theorem Id.of_triple {γ : Type} {prog : Id γ} {Q : γ → Prop}
    (h : ⦃⌜True⌝⦄ prog ⦃⇓r => ⌜Q r⌝⦄) : Q prog.run := by
  simp only [Triple, wp, PredTrans.apply, Id.run] at h
  exact h True.intro

set_option linter.flexible false in
/-- `bestReader` returns a reader with a record in memory, and returns one whenever some
reader has a record in memory. -/
private theorem bestReader_spec (key : α → Nat) (rs : Array (RunReader α)) :
    (∀ j, bestReader key rs = some j → (rs[j].head?).isSome) ∧
      (bestReader key rs = none → ∀ j : Fin rs.size, rs[j].head? = none) := by
  unfold bestReader
  refine Id.of_triple (Q := fun (r : Option (Fin rs.size)) =>
    (∀ j : Fin rs.size, r = some j → (rs[j].head?).isSome) ∧
    (r = none → ∀ j : Fin rs.size, rs[j].head? = none)) ?_
  mvcgen
  case inv1 => exact ⇓ (xs, best) => ⌜(∀ b, best = some b → (rs[b.1].head?).isSome) ∧
    (best = none → ∀ j : Fin rs.size, j.1 ∈ xs.prefix → rs[j].head? = none)⌝
  all_goals simp_all +zetaDelta [range_toList]
  rename_i x hnone heq hinv
  intro hb j hj
  rcases hj with hj | hj
  · exact hinv.2 hb j hj
  · have hx : x = none := by cases x <;> simp_all
    obtain ⟨j, hjlt⟩ := j
    simp only at hj
    subst hj
    rw [heq, hx]

end WellFormedProofs

/-- Merge up to `k` runs (in order) into one run. -/
private def mergeGroup (key : α → Nat) (group : Array (Array (Array α))) :
    DevM (Array (Array α)) := do
  let mut rs : Array (RunReader α) := #[]
  let mut total := 0
  for run in group do
    total := total + run.foldl (· + ·.size) 0
    if h : 0 < run.size then
      let blk ← readRaw run 0 h
      rs := rs.push ⟨run, 1, blk, 0⟩
    else
      -- An empty run contributes nothing (`formRuns` never makes one).
      rs := rs.push ⟨run, 0, #[], 0⟩
  let mut w := Writer.empty P.B
  for _ in [0:total] do
    if let some j := bestReader key rs then
      let r := rs[j]
      if let some a := r.head? then
        w ← w.push P.B a
        rs := rs.set j (← r.advance)
  w.close

private theorem foldl_add_size (L : List (Array α)) (n : Nat) :
    L.foldl (fun acc b => acc + b.size) n = n + (L.map Array.size).sum := by
  induction L generalizing n with
  | nil => simp
  | cons x L ih => simp only [List.foldl_cons, ih, List.map_cons, List.sum_cons]; omega

private theorem sizesAt_range'_all (run : Array (Array α)) :
    sizesAt run (List.range' 0 run.size) = (run.toList.map Array.size).sum := by
  rw [← List.range_eq_range', sizesAt_range, List.take_of_length_le (by simp)]

/-- A fresh reader of a nonempty run has all its records left. -/
private theorem rem_fresh (run : Array (Array α)) (h : 0 < run.size) :
    (⟨run, 1, run[0], 0⟩ : RunReader α).rem = (run.toList.map Array.size).sum := by
  have := sizesAt_range'_succ run h
  simp only [Nat.sub_zero, Nat.zero_add] at this
  simp only [RunReader.rem, Nat.sub_zero]
  rw [← sizesAt_range'_all, this]

private theorem rem_empty (run : Array (Array α)) (h : ¬ 0 < run.size) :
    (⟨run, 0, #[], 0⟩ : RunReader α).rem = (run.toList.map Array.size).sum := by
  have : run.size = 0 := by omega
  simp [RunReader.rem, this, sizesAt, Array.toList_eq_nil_iff.mpr (Array.size_eq_zero_iff.mp this)]

private theorem good_fresh (run : Array (Array α)) (hne : ∀ b ∈ run, 0 < b.size)
    (h : 0 < run.size) : (⟨run, 1, run[0], 0⟩ : RunReader α).Good :=
  ⟨hne, h, Nat.zero_le _, fun h0 => absurd h0.symm (Nat.pos_iff_ne_zero.mp (hne _ (by simp)))⟩

private theorem good_empty (run : Array (Array α)) (h : ¬ 0 < run.size) :
    (⟨run, 0, #[], 0⟩ : RunReader α).Good :=
  ⟨fun _ hb => absurd (Array.size_pos_of_mem hb) h, Nat.zero_le _, Nat.le_refl _,
    fun _ => (Nat.eq_zero_of_not_pos h).symm⟩

private theorem mem_of_toList_eq {β : Type} {xs : Array β} {pref suff : List β} {cur : β}
    (h : xs.toList = pref ++ cur :: suff) : cur ∈ xs := by
  rw [← Array.mem_toList_iff, h]; simp

private theorem RunReader.isSome_head? (r : RunReader α) :
    r.head?.isSome ↔ r.pos < r.blk.size := by
  simp [RunReader.head?]

private theorem exists_pos_of_sum_pos {β : Type} (f : β → Nat) :
    ∀ (l : List β), 0 < (l.map f).sum → ∃ x ∈ l, 0 < f x := by
  intro l
  induction l with
  | nil => simp
  | cons y l ih =>
    intro h
    by_cases hy : 0 < f y
    · exact ⟨y, by simp, hy⟩
    · obtain ⟨x, hx, hfx⟩ := ih (by simp at h; omega)
      exact ⟨x, by simp [hx], hfx⟩

private theorem sum_map_set {β : Type} (f : β → Nat) :
    ∀ (l : List β) (i : Nat) (h : i < l.length) (x : β),
      ((l.set i x).map f).sum + f l[i] = (l.map f).sum + f x := by
  intro l
  induction l with
  | nil => intro i h; simp at h
  | cons y l ih =>
    intro i h x
    cases i with
    | zero => simp; omega
    | succ i =>
      have := ih i (by simpa using h) x
      simp only [List.set_cons_succ, List.map_cons, List.sum_cons, List.getElem_cons_succ]
      omega

private theorem sum_set : ∀ (l : List Nat) (i : Nat) (h : i < l.length) (x : Nat),
    (l.set i x).sum + l[i] = l.sum + x := by
  intro l i h x
  have := sum_map_set id l i h x
  simpa using this

/-- The merge's count after one push and one advance. -/
private theorem merge_step_sum (rs : Array (RunReader α)) (j : Fin rs.size) (r' : RunReader α)
    {c T cur : Nat} (hsum : c + (rs.toList.map RunReader.rem).sum = T) (hcnt : c = cur)
    (hrem : r'.rem + 1 = rs[j].rem) :
    cur + 1 + ((rs.toList.map RunReader.rem).set j r'.rem).sum = T := by
  have hs := sum_set (rs.toList.map RunReader.rem) j (by simp) r'.rem
  simp only [List.getElem_map, Array.getElem_toList] at hs
  simp only [Fin.getElem_fin] at hrem
  omega

/-- While the readers hold records, `bestReader` picks one with a record in memory. -/
private theorem bestReader_head (key : α → Nat) (rs : Array (RunReader α))
    (hg : ∀ r ∈ rs, r.Good) (hpos : 0 < (rs.toList.map RunReader.rem).sum) :
    ∃ j a, bestReader key rs = some j ∧ rs[j].head? = some a := by
  obtain ⟨r, hr, hrem⟩ := exists_pos_of_sum_pos _ _ hpos
  have hhead : r.head?.isSome :=
    (RunReader.isSome_head? r).mpr (RunReader.pos_lt_of_rem (hg r (by simpa using hr)) hrem)
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
  have spec := bestReader_spec key rs
  cases hb : bestReader key rs with
  | none =>
    have := spec.2 hb ⟨i, by simpa using hi⟩
    simp_all
  | some j =>
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (spec.1 j hb)
    exact ⟨j, a, rfl, ha⟩

section WellFormedProofs
open Std.Do
set_option linter.deprecated.syntax false

set_option linter.flexible false in
/-- Merging a group of runs with nonempty blocks writes all their records, re-blocked. -/
@[spec] private theorem mergeGroup_spec (key : α → Nat) (group : Array (Array (Array α)))
    (hne : ∀ run ∈ group, ∀ b ∈ run, 0 < b.size) :
    ⦃⌜True⌝⦄ mergeGroup (P := P) key group
    ⦃post⟨fun out => ⌜(out.toList.map Array.size) = shape P.B (flatSizes group).sum⌝,
      fun _ => ⌜True⌝⟩⦄ := by
  mvcgen [mergeGroup, readRaw, hold]
  case inv1 => exact post⟨fun (xs, (rs, total)) =>
    ⌜(∀ r ∈ rs, RunReader.Good r) ∧ (rs.toList.map RunReader.rem).sum = total ∧
      total = (xs.prefix.flatMap fun r => r.toList.map Array.size).sum⌝, fun _ => ⌜True⌝⟩
  case inv2 =>
    rename_i tot _ _ _
    exact post⟨fun (xs, (rs, w)) => ⌜Writer.Inv P.B w ∧ (∀ r ∈ rs, RunReader.Good r) ∧
      w.count + (rs.toList.map RunReader.rem).sum = tot ∧ w.count = xs.prefix.length⌝,
      fun _ => ⌜True⌝⟩
  all_goals (try have hc := mem_of_toList_eq ‹group.toList = _ ++ _ :: _›)
  all_goals (try have hb := hne _ hc)
  all_goals (try have hr := ‹[:_].toList = _ ++ _ :: _›)
  all_goals (try have hlt := lt_of_range_eq hr)
  all_goals (try have hpref := range_eq_append_cons (by rwa [range_toList] at hr))
  all_goals simp_all +zetaDelta [rem_fresh, rem_empty, foldl_add_size, ← Array.foldl_toList]
  case vc1.step.isTrue =>
    intro r hr; rcases hr with hr | rfl
    · simp_all
    · exact good_fresh _ hb ‹_›
  case vc2.step.isFalse =>
    intro r hr; rcases hr with hr | rfl
    · simp_all
    · exact good_empty _ (by simp)
  case vc5.step.h_1.h_1.post.success.pre =>
    exact (RunReader.isSome_head? _).mp
      (Option.isSome_iff_exists.mpr ⟨_, ‹RunReader.head? _ = some _›⟩)
  case vc11.post.success.pre => exact ⟨Writer.inv_empty P.B_pos, rfl⟩
  case vc6.step.h_1.h_1.post.success.post.success =>
    obtain ⟨-, hg, hsum, hcnt⟩ := ‹Writer.Inv P.B _ ∧ (∀ r ∈ _, RunReader.Good r) ∧ _›
    obtain ⟨hgood, hrem⟩ := ‹RunReader.Good _ ∧ _ + 1 = _›
    exact ⟨fun r hr => (Array.mem_or_eq_of_mem_set hr).elim (hg r) (fun h => h ▸ hgood),
      merge_step_sum _ _ _ hsum hcnt hrem⟩
  case vc9.step.h_1.h_2 =>
    obtain ⟨-, hg, hsum, hcnt⟩ := ‹Writer.Inv P.B _ ∧ _›
    obtain ⟨j, a, hj, ha⟩ := bestReader_head key _ hg (by omega)
    simp_all
  case vc10.step.h_2 =>
    obtain ⟨-, hg, hsum, hcnt⟩ := ‹Writer.Inv P.B _ ∧ _›
    obtain ⟨j, a, hj, ha⟩ := bestReader_head key _ hg (by omega)
    simp only [hj] at *
    subst_vars
    simp_all
  case vc12.post.success.post.success.post.success =>
    intro hwf
    obtain ⟨hw, -⟩ := ‹Writer.Inv P.B _ ∧ _›
    have := hwf P hw
    rw [wellFormed_iff_shape] at this
    simpa [flatSizes] using this

end WellFormedProofs

/-- One merge pass: the runs merged `k` at a time. -/
private def mergePass (key : α → Nat) (runs : Array (Array (Array α))) :
    DevM (Array (Array (Array α))) := do
  let mut out : Array (Array (Array α)) := #[]
  for g in [0:runs.size ⌈/⌉ P.k] do
    out := out.push (← mergeGroup (P := P) key (runs.extract (g * P.k) ((g + 1) * P.k)))
  pure out

private theorem flatSizes_extract_append (runs : Array (Array (Array α))) {a b : Nat}
    (h : a ≤ b) :
    flatSizes (runs.extract 0 a) ++ flatSizes (runs.extract a b) =
      flatSizes (runs.extract 0 b) := by
  simp only [flatSizes, Array.toList_extract, ← List.flatMap_append]
  congr 1
  simp only [List.extract, List.drop_zero, Nat.sub_zero]
  have := List.take_add (l := runs.toList) (i := a) (j := b - a)
  rwa [Nat.add_sub_cancel' h, eq_comm] at this

private theorem flatSizes_extract_all (runs : Array (Array (Array α))) {b : Nat}
    (h : runs.size ≤ b) : flatSizes (runs.extract 0 b) = flatSizes runs := by
  simp only [flatSizes, Array.toList_extract, List.extract, List.drop_zero, Nat.sub_zero]
  rw [List.take_of_length_le (by simpa using h)]

private theorem pos_of_mem_extract {runs : Array (Array (Array α))} {n a b : Nat}
    (hruns : flatSizes runs = shape P.B n) :
    ∀ run ∈ runs.extract a b, ∀ blk ∈ run, 0 < blk.size := by
  intro run hrun blk hblk
  apply pos_of_mem_shape P.B_pos (n := n)
  rw [← hruns, flatSizes, List.mem_flatMap]
  have hmem : run ∈ (runs.extract a b).toList := Array.mem_toList_iff.mpr hrun
  rw [Array.toList_extract, List.extract] at hmem
  exact ⟨run, List.mem_of_mem_drop (List.mem_of_mem_take hmem),
    List.mem_map.mpr ⟨blk, Array.mem_toList_iff.mpr hblk, rfl⟩⟩

/-- One group of a merge pass: appending the group's re-blocked records to the re-blocked
earlier groups gives the re-blocked records of all of them. -/
private theorem mergePass_step {runs out : Array (Array (Array α))} {r : Array (Array α)}
    {n a b : Nat} (hab : a ≤ b) (hruns : flatSizes runs = shape P.B n)
    (hout : flatSizes out = shape P.B (flatSizes (runs.extract 0 a)).sum)
    (hr : r.toList.map Array.size = shape P.B (flatSizes (runs.extract a b)).sum) :
    flatSizes (out.push r) = shape P.B (flatSizes (runs.extract 0 b)).sum := by
  have h12 := flatSizes_extract_append runs hab
  have h123 := flatSizes_extract_append runs (a := b) (b := b + runs.size) (by omega)
  rw [flatSizes_extract_all runs (b := b + runs.size) (by omega), ← h12] at h123
  have := shape_sum_append P.B_pos (L₀ := []) (L₁ := flatSizes (runs.extract 0 a))
    (L₂ := flatSizes (runs.extract a b)) (L₃ := flatSizes (runs.extract b (b + runs.size)))
    (by rw [List.nil_append, h123, hruns])
  rw [flatSizes_push, hout, hr, this, ← List.sum_append, h12]

private theorem le_ceilDiv_mul (a k : Nat) (hk : 0 < k) : a ≤ (a ⌈/⌉ k) * k := by
  rw [Nat.ceilDiv_eq_add_pred_div]
  have h1 := Nat.div_add_mod (a + k - 1) k
  have h2 := Nat.mod_lt (a + k - 1) hk
  rw [Nat.mul_comm] at h1
  omega

section WellFormedProofs
open Std.Do
set_option linter.deprecated.syntax false

set_option linter.flexible false in
/-- A merge pass keeps the runs' concatenated block sizes those of a well-formed stream of
`n` records. Only the last group can hold the partial block, so re-blocking each group
separately changes nothing. -/
private theorem mergePass_spec (key : α → Nat) (runs : Array (Array (Array α)))
    (n : Nat) :
    ⦃⌜(flatSizes runs) = shape P.B n⌝⦄ mergePass (P := P) key runs
    ⦃post⟨fun out => ⌜(flatSizes out) = shape P.B n⌝, fun _ => ⌜True⌝⟩⦄ := by
  mvcgen [mergePass]
  case inv1 => exact post⟨fun (xs, out) =>
    ⌜(flatSizes out) = shape P.B (flatSizes (runs.extract 0 (xs.prefix.length * P.k))).sum⌝,
    fun _ => ⌜True⌝⟩
  all_goals (try have hr := ‹[:_].toList = _ ++ _ :: _›)
  all_goals (try have hpref := range_eq_append_cons (by rwa [range_toList] at hr))
  all_goals simp_all +zetaDelta [range_toList]
  case vc1.hne => exact pos_of_mem_extract ‹flatSizes runs = shape P.B n›
  case vc2.step.post.success =>
    exact mergePass_step (Nat.mul_le_mul_right _ (Nat.le_succ _)) ‹_› ‹_› ‹_›
  case vc4.pre => simp [flatSizes, shape_zero]
  case vc5.post.success =>
    rw [flatSizes_extract_all runs (le_ceilDiv_mul _ _ (by have := P.two_le_k; omega)),
      ‹flatSizes runs = shape P.B n›, sum_shape P.B_pos]

/-- `mergePass_spec` with the record count read off the runs, for `mvcgen`. -/
@[spec] private theorem mergePass_spec' (key : α → Nat) (runs : Array (Array (Array α))) :
    ⦃⌜(flatSizes runs) = shape P.B (flatSizes runs).sum⌝⦄ mergePass (P := P) key runs
    ⦃post⟨fun out => ⌜(flatSizes out) = shape P.B (flatSizes runs).sum⌝, fun _ => ⌜True⌝⟩⦄ :=
  mergePass_spec key runs _

end WellFormedProofs

/-- The external merge sort's blocks: form runs, then merge until one run is left. -/
private def sortBlocks (key : α → Nat) (s : DevStream P α) : DevM (Array (Array α)) := do
  let mut runs ← formRuns key s
  for _ in [0:runs.size] do
    if 1 < runs.size then
      runs ← mergePass (P := P) key runs
  pure (runs.foldl (· ++ ·) #[])

private theorem foldl_append_toList :
    ∀ (L : List (Array (Array α))) (acc : Array (Array α)),
      (L.foldl (· ++ ·) acc).toList = acc.toList ++ L.flatMap Array.toList := by
  intro L
  induction L with
  | nil => simp
  | cons x L ih => intro acc; simp [ih]

/-- The runs, concatenated, have their concatenated block sizes. -/
private theorem sizes_foldl_append (runs : Array (Array (Array α))) :
    (runs.foldl (· ++ ·) #[]).toList.map Array.size = flatSizes runs := by
  rw [← Array.foldl_toList, foldl_append_toList]
  simp [flatSizes, List.map_flatMap]

section WellFormedProofs
open Std.Do
set_option linter.deprecated.syntax false

set_option linter.flexible false in
/-- A successful run of `sortBlocks key s` returns a well-formed stream of `s.length`
records: run formation and each merge pass keep the runs' concatenated block sizes those of
a well-formed stream of `s.length` records. -/
private theorem sortBlocks_wellFormed (key : α → Nat) (s : DevStream P α) {st : DevStats}
    {blocks st'} (h : (sortBlocks key s).run st = .ok blocks st') :
    WellFormed P blocks s.length := by
  refine EStateM.of_wp_run_eq h
    (fun | .ok b _ => WellFormed P b s.length | .error .. => True) ?_
  mvcgen [sortBlocks]
  case inv1 => exact post⟨fun (_, runs) => ⌜(flatSizes runs) = shape P.B s.length⌝,
    fun _ => ⌜True⌝⟩
  all_goals simp_all [sum_shape P.B_pos]
  rwa [wellFormed_iff_shape, sizes_foldl_append]

end WellFormedProofs

/-! ### Merge-join -/

/-- Advance `r` past records whose key is below `k` (at most `bound` of them). -/
private def skipBelow {β : Type} (keyB : β → Nat) (k bound : Nat) (r : RunReader β) :
    DevM (RunReader β) := do
  let mut r := r
  for _ in [0:bound] do
    match r.head? with
    | some b => if keyB b < k then r ← r.advance else break
    | none => break
  pure r

/-- One pass over both inputs: each `a` meets the first `b` with `keyB b = keyA a`, if any.
The `bs` side moves only past keys below `keyA a`, and never past a match, so later `a`s
with the same key meet the same `b`. In memory: a block of each input and the output
block. Correct when both inputs are sorted by their keys. -/
private def mergeJoinBlocks {β γ : Type} (keyA : α → Nat) (keyB : β → Nat)
    (f : α → Option β → γ) (as : DevStream P α) (bs : DevStream P β) :
    DevM (Array (Array γ)) := do
  let mut r : RunReader β := ⟨bs.blocks, 0, #[], 0⟩
  if h : 0 < as.blocks.size ∧ 0 < bs.blocks.size then
    let blk ← readRaw bs.blocks 0 h.2
    r := ⟨bs.blocks, 1, blk, 0⟩
  let mut w := Writer.empty P.B
  for h : i in [0:as.blocks.size] do
    let blk ← readBlock as i h.upper
    for a in blk do
      r ← skipBelow keyB (keyA a) bs.len r
      let m := match r.head? with
        | some b => if keyB b == keyA a then some b else none
        | none => none
      w ← w.push P.B (f a m)
    release blk.size
  release r.blk.size
  -- `r.next` blocks of `bs` were read (each once); the rest were skipped.
  modify fun st => { st with skips := st.skips + (bs.blocks.size - r.next) }
  w.close

section WellFormedProofs
open Std.Do
set_option linter.deprecated.syntax false

/-- Every device computation meets the trivial specification. -/
private theorem triple_true {γ : Type} (x : DevM γ) :
    ⦃⌜True⌝⦄ x ⦃post⟨fun _ => ⌜True⌝, fun _ => ⌜True⌝⟩⦄ := by
  simp only [Triple, wp, PredTrans.apply]
  intro s _
  dsimp only
  split <;> simp

@[spec] private theorem skipBelow_spec {β : Type} (keyB : β → Nat) (k bound : Nat)
    (r : RunReader β) :
    ⦃⌜True⌝⦄ skipBelow keyB k bound r ⦃post⟨fun _ => ⌜True⌝, fun _ => ⌜True⌝⟩⦄ :=
  triple_true _

/-- A successful run of `mergeJoinBlocks` returns a well-formed stream of `as.length`
records: each record of `as` pushes exactly one output. -/
private theorem mergeJoinBlocks_wellFormed {β γ : Type} (keyA : α → Nat) (keyB : β → Nat)
    (f : α → Option β → γ) (as : DevStream P α) (bs : DevStream P β) {st : DevStats}
    {blocks st'} (h : (mergeJoinBlocks keyA keyB f as bs).run st = .ok blocks st') :
    WellFormed P blocks as.length := by
  refine EStateM.of_wp_run_eq h
    (fun | .ok b _ => WellFormed P b as.length | .error .. => True) ?_
  mvcgen [mergeJoinBlocks, readBlock, readRaw, hold, release]
  case inv1 => exact post⟨fun (xs, (_, w)) =>
    ⌜Writer.Inv P.B w ∧ w.count = sizesAt as.blocks xs.prefix⌝, fun _ => ⌜True⌝⟩
  case inv3 => exact post⟨fun (xs, (_, w)) =>
    ⌜Writer.Inv P.B w ∧ w.count = sizesAt as.blocks xs.prefix⌝, fun _ => ⌜True⌝⟩
  case inv2 =>
    rename_i wo _ _ _ _ _ _ _
    exact post⟨fun (xs, (_, w)) => ⌜Writer.Inv P.B w ∧ w.count = wo.2.count + xs.prefix.length⌝,
      fun _ => ⌜True⌝⟩
  case inv4 =>
    rename_i wo _ _ _ _ _ _ _
    exact post⟨fun (xs, (_, w)) => ⌜Writer.Inv P.B w ∧ w.count = wo.2.count + xs.prefix.length⌝,
      fun _ => ⌜True⌝⟩
  all_goals (try have hlt := lt_of_range_eq ‹[:_].toList = _ ++ _ :: _›)
  all_goals simp_all +zetaDelta [sizesAt_nil, sizesAt_append_single, sizesAt_all as.wf,
    DevStream.length, Writer.inv_empty P.B_pos, Writer.count_empty]
  all_goals omega

end WellFormedProofs

/-! ### Operations -/

/-- Map and filter in one pass (`List.filterMap`). -/
def filterMap (f : α → Option β) (s : DevStream P α) :
    DevM {t : DevStream P β // t.length ≤ s.length} := do
  let ⟨r, h⟩ ← withSpec (filterMapBlocks f s) fun _ _ _ => filterMapBlocks_wellFormed f s
  pure ⟨⟨r.1, r.2, h.1⟩, h.2⟩

/-- The first `⌊n/2⌋` records and the rest, both copied. -/
def split (s : DevStream P α) :
    DevM {p : DevStream P α × DevStream P α //
      p.1.length = s.length / 2 ∧ p.2.length = s.length - s.length / 2} := do
  let ⟨r, h⟩ ← withSpec (splitBlocks s) fun _ _ _ => splitBlocks_wellFormed s
  pure ⟨(⟨r.1, s.length / 2, h.1⟩, ⟨r.2, s.length - s.length / 2, h.2⟩), rfl, rfl⟩

/-- Concatenation, copied. -/
def append (s t : DevStream P α) :
    DevM {u : DevStream P α // u.length = s.length + t.length} := do
  let ⟨blocks, h⟩ ← withSpec (appendBlocks s t) fun _ _ _ => appendBlocks_wellFormed s t
  pure ⟨⟨blocks, s.length + t.length, h⟩, rfl⟩

/-- Stable sort by `key` (`List.mergeSort`), as an external merge sort. -/
def sortBy (key : α → Nat) (s : DevStream P α) :
    DevM {t : DevStream P α // t.length = s.length} := do
  let ⟨blocks, h⟩ ← withSpec (sortBlocks key s) fun _ _ _ => sortBlocks_wellFormed key s
  pure ⟨⟨blocks, s.length, h⟩, rfl⟩

/-- Left outer merge-join, first match (as `ExtMem.mergeJoin`): each `a` of `as` gives
`f a (some b)` for the first `b` of `bs` with `keyB b = keyA a`, or `f a none`. Needs both
inputs sorted by their keys. Reads `bs` only as far as it needs, and counts the blocks of
`bs` it never read in `skips`. -/
def mergeJoin {β γ : Type} (keyA : α → Nat) (keyB : β → Nat) (f : α → Option β → γ)
    (as : DevStream P α) (bs : DevStream P β) :
    DevM {t : DevStream P γ // t.length = as.length} := do
  let ⟨blocks, h⟩ ← withSpec (mergeJoinBlocks keyA keyB f as bs) fun _ _ _ =>
    mergeJoinBlocks_wellFormed keyA keyB f as bs
  pure ⟨⟨blocks, as.length, h⟩, rfl⟩

/-- Read a stream that fits in memory into a list. The list belongs to algorithm code and
is not counted in `held`. -/
def load (s : DevStream P α) (_h : s.length ≤ P.M) :
    DevM {l : List α // l.length = s.length} := do
  let ⟨acc, h⟩ ← withSpec (loadBlocks s) fun _ _ _ => loadBlocks_size s
  pure ⟨acc.toList, by simpa using h⟩

/-- Write a list out as a stream. The list belongs to algorithm code and is not counted in
`held`. -/
def store (l : List α) : DevM {s : DevStream P α // s.length = l.length} := do
  let ⟨blocks, h⟩ ← withSpec (storeBlocks (P := P) l) fun _ _ _ => storeBlocks_wellFormed l
  pure ⟨⟨blocks, l.length, h⟩, rfl⟩

/-! ### Uncharged access, for tests and benchmarks

Algorithm code is generic and never names `DevStream`, so it cannot call these. -/

/-- The stream holding `l`: `store`, with the counts set back to what they were before. -/
def ofList (l : List α) : DevM {s : DevStream P α // s.length = l.length} := do
  let st ← get
  let r ← store l
  set st
  pure r

/-- The stream's records, in order. -/
def toList (s : DevStream P α) : List α :=
  (s.blocks.foldl (· ++ ·) #[]).toList

/-- The stream with these blocks and length, if well formed (else throws). For testing
`build`'s check. -/
def ofBlocks (blocks : Array (Array α)) (n : Nat) : DevM (DevStream P α) := do
  let ⟨s, _⟩ ← build "ofBlocks" blocks n
  pure s

end DevStream

end ExtCC
