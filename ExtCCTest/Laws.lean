module

import ExtCC.Laws.TimeM
import Mathlib.Algebra.Group.Nat.Defs

/-!
# Tests: `MonadResult` for `TimeM`

CSLib's `TimeM ℕ` is a lawful monad with a `MonadResult` instance, and `result` returns
the value while the charged cost stays in `time`.
-/

open ExtCC Cslib.Algorithms.Lean

example : LawfulMonad (TimeM ℕ) := inferInstance
example : MonadResult (TimeM ℕ) := inferInstance

-- A charged computation: tick 5, then return 3. `result` is 3; the cost 5 is in `time`.
example : MonadResult.result (do TimeM.tick 5; pure 3 : TimeM ℕ ℕ) = 3 := rfl
example : (do TimeM.tick 5; pure 3 : TimeM ℕ ℕ).time = 5 := rfl
