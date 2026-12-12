#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
set -euo pipefail

script_dir="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
modules="$(mktemp)"
trap 'rm -f -- "$modules"' EXIT

(
  cd -- "$script_dir/../../stdlib"
  find IsaWitness/Std.lean IsaWitness/Std -type f -name "*.lean" -print |
    sed -e 's/\.lean$//' -e 's|/|.|g' | LC_ALL=C sort
) > "$modules"

"$script_dir/run-chip-tool.sh" scripts/CheckLedger.lean ../stdlib/forms.tsv "$modules"
