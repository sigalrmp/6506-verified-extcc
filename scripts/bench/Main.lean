module

import Bench

/-!
# The `bench` executable

`lake exe bench list` lists the sweeps; `lake exe bench sweep NAME [--dry-run]
[--out FILE] [--charge-limit N]` runs one and writes CSV. See `scripts/bench/Bench.lean`.
-/

public def main (args : List String) : IO UInt32 :=
  Bench.main args
