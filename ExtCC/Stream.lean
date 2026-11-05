module

/-!
# Model streams

`ModelStream α` is the proof model's stream: a pure representation of a sequence of
records (a list behind a private constructor), not a model of the hardware. Algorithm
code treats it as opaque: the constructor and the underlying list are private to this file, so the data
should only be reachable through the charged stream operations.

`contents` exposes the list for *specifications and proofs only*. It is `noncomputable`,
so any executable definition that calls it fails to compile.

**Known hole (open):** the structure's `casesOn` stays public and compiles, so
`ModelStream.casesOn s id` reads the list for free. Hiding the definition instead
(`def ModelStream α := List α` without `@[expose]`) closes it, but hits a current
compiler limitation for modules: no computable function can take a hidden-type argument.
-/

public section

universe u

namespace ExtCC

/-- The proof model's stream of records. The constructor and field are private: code
outside this file can neither build a stream from a list nor read one back (but see the
`casesOn` hole in the module docstring). -/
structure ModelStream (α : Type u) where
  private mk ::
  private data : List α

namespace ModelStream

variable {α : Type u}

/-- The stream's records as a list, for stating and proving theorems. `noncomputable`
so that executable algorithm code cannot use it to read a stream for free. -/
noncomputable def contents (s : ModelStream α) : List α := s.data

/-- The number of records. Free, not charged: a real system stores a stream's length
alongside it (confirmed design decision). -/
def length (s : ModelStream α) : Nat := s.data.length

@[simp] theorem length_eq (s : ModelStream α) : s.length = s.contents.length := by
  unfold length contents; rfl

end ModelStream

end ExtCC
