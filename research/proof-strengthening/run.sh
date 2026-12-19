#!/usr/bin/env bash
# Rerun the proof-strengthening probes against the current oleans.
# Usage (from the repository root): research/proof-strengthening/run.sh axioms|unused|nofive|bridges|docnames
# The probes import every tracked lean/ClassicalSchur module except the
# axiom-audit files. They read existing oleans and never build; run
# `lake build` first if `lake build --no-build` reports stale modules.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
root="$(cd "$here/../.." && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT

header() {
  git -C "$root" ls-files 'lean/ClassicalSchur/*.lean' \
    | grep -v 'AxiomAudit\.lean$' \
    | sed -e 's#^lean/##' -e 's#\.lean$##' -e 's#/#.#g' -e 's#^#import #'
  echo "import SchurSix538"
}

probe() {  # $1 = body file, $2 = trailing command (may be empty)
  { header; cat "$here/$1"; echo; echo "$2"; } > "$tmp/Probe.lean"
  (cd "$root/lean" && lake env lean "$tmp/Probe.lean")
}

case "${1:-}" in
  axioms)   probe axiom_sweep.lean.in "#axiom_sweep ClassicalSchur" ;;
  unused)   probe deep_unused.lean.in "#deep_unused ClassicalSchur" ;;
  nofive)   probe nofive_consumers.lean.in "" ;;
  bridges)  (cd "$root/lean" && lake env lean "$here/bridges.lean") ;;
  docnames)
    probe names_dump.lean.in "" > "$tmp/names.txt"
    (cd "$root" && uv run --no-project --with markdown-it-py python3 "$here/docnames.py" . "$tmp/names.txt") ;;
  *) echo "usage: $0 axioms|unused|nofive|bridges|docnames" >&2; exit 2 ;;
esac
