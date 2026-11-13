module

/-!
# Timing helper for scripts and benchmarks

`timeIt` times a pure computation between two clock reads. Pure code has no data
dependency on the IO world, so a plain `let` between the reads may be moved before the
first or after the second by the compiler (whose output the interpreter also runs).
`timeIt` takes the work as a thunk and runs it through `force`, which cannot be inlined,
so the work is an IO step sequenced between the reads.

Built as the `Timing` library: `lake build ExtCC Timing`, then
`lake env lean scripts/timing/<File>.lean`.
-/

public section

/-- Evaluate `f ()` as an IO step. Not inlined or extracted, so the evaluation stays at
the point of the call. -/
@[noinline, never_extract] def force {α : Type} (f : Unit → α) : IO α := pure (f ())

/-- Run `f ()` between two clock reads; return its result and the elapsed milliseconds.
Use the result after the call, so it is consumed after the second read.

The input of the work must not be a closed term (make it depend on a loop variable or
a parameter), or the compiler may precompute the work. Build the input before the call
and also use it outside the thunk (e.g. print its size), so its construction is not moved
into the timed region. If `large` and the time is 0 ms, prints a warning: on a large
input that suggests the work was not timed. -/
def timeIt {α : Type} (label : String) (f : Unit → α) (large : Bool := false) :
    IO (α × Nat) := do
  let t0 ← IO.monoMsNow
  let a ← force f
  let t1 ← IO.monoMsNow
  let ms := t1 - t0
  if large && ms == 0 then
    IO.eprintln s!"warning: {label} took 0 ms on a large input; the work may not have been timed"
  pure (a, ms)

end
