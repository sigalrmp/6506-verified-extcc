#!/bin/sh
# Regenerate the stored Lean references used by tests/check_gen.sh:
#   tests/lean_edges.sha256  `<sha256> <edge count> <graph>` for each graph in tests/edge_specs.txt
#   tests/lean_specs.txt     Bench's `main` sweep, one `family,params,permute,seed,M,B,k,c` per line
#   tests/lean_ops.txt       exact device counters per operation and cc forests (lean/DumpOps.lean)
#
# Usage: lean/make_refs.sh LEAN_CHECKOUT   (run from scripts/cpp)
# LEAN_CHECKOUT is a checkout of the Lean project with `ExtCC`, `Workload` and `Bench` built;
# the script only runs `lake env lean --run` there. Takes about a minute.
set -eu
REPO=$1
HERE=$(pwd)
TMP=$(mktemp -d)
(cd "$REPO" && lake env lean --run "$HERE/lean/DumpEdges.lean" batch "$HERE/tests/edge_specs.txt" "$TMP")
(cd "$REPO" && lake env lean --run "$HERE/lean/DumpEdges.lean" specs) > tests/lean_specs.txt
(cd "$REPO" && lake env lean --run "$HERE/lean/DumpOps.lean") > tests/lean_ops.txt
: > tests/lean_edges.sha256
i=0
while IFS= read -r line; do
  [ -z "$line" ] && continue
  h=$(shasum -a 256 < "$TMP/$i.txt" | cut -d' ' -f1)
  n=$(wc -l < "$TMP/$i.txt" | tr -d ' ')
  echo "$h $n $line" >> tests/lean_edges.sha256
  i=$((i + 1))
done < tests/edge_specs.txt
rm -rf "${TMP:?}"
echo "wrote tests/lean_edges.sha256 ($i graphs), tests/lean_specs.txt and tests/lean_ops.txt"
