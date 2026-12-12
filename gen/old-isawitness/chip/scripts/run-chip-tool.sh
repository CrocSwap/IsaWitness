#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
set -euo pipefail

cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."
chip_artifacts="$PWD/.lake/build/lib/lean/IsaWitness"
stdlib="$(realpath ../stdlib)"
python3 -B "$stdlib/scripts/package_layout.py" --artifacts
std_artifacts="$stdlib/.lake/std-artifacts/IsaWitness"
joined_path=$(mktemp -d)
trap 'rm -r -- "$joined_path"' EXIT

# Both packages contribute to the IsaWitness prefix. Give Lean one prefix root.
mkdir "$joined_path/IsaWitness"
ln -s -- "$chip_artifacts"/Chip* "$std_artifacts"/Std* "$joined_path/IsaWitness/"
lake env bash -c '
  export LEAN_PATH="$1:$LEAN_PATH"
  shift
  exec lean -M12288 -j1 --run "$@"
' bash "$joined_path" "$@"
