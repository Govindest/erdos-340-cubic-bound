#!/usr/bin/env bash
set -euo pipefail

source_dir="$(cd -- "$(dirname -- "$0")" && pwd)"
fc_dir="${OMA_FC:-$HOME/MathLab/open-math-agents1/.oma/formal-conjectures}"
build_dir="$(mktemp -d "${TMPDIR:-/tmp}/mathlab-sidon.XXXXXXXX")"
trap 'rm -rf -- "$build_dir"' EXIT
export PATH="$HOME/.elan/bin:$PATH"

cd "$fc_dir"
test "$(git rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
lake env lean --version
export LEAN_PATH="$build_dir${LEAN_PATH:+:$LEAN_PATH}"

for module in ForwardWitness Certificate Asymptotic Bounds Finite Main; do
  lake env lean --root="$source_dir" -o "$build_dir/$module.olean" \
    "$source_dir/$module.lean"
done

python3 "$source_dir/certificate.py"
