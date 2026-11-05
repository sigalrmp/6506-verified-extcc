module

public import Cslib.Algorithms.Lean.TimeM
public import ExtCC.Laws

/-!
# `MonadResult` for CSLib's `TimeM`

The proof model's cost monad is `TimeM ℕ`, used directly. Its `result` is the returned value,
`ret`, ignoring the accumulated cost `time`; both laws hold by `rfl` (CSLib's `ret_pure`
and `ret_bind`). Kept out of `ExtCC/Laws.lean` so the laws don't depend on CSLib.
-/

public section

namespace ExtCC

instance {T : Type} [AddZero T] : MonadResult (Cslib.Algorithms.Lean.TimeM T) where
  result x := x.ret
  result_pure _ := rfl
  result_bind _ _ := rfl

end ExtCC
