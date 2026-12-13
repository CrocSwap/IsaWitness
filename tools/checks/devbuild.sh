#!/bin/bash
# SPDX-License-Identifier: Apache-2.0
# Shared dev-build entry point (D708). Tooling, not a gate: nothing calls it automatically; the land is the
# enforcing check. Usage, from a worktree of the rewrite repo on gb10:
#   tools/checks/devbuild.sh [<worktree> [<base>]]        (defaults: the current worktree, rewrite)
# 1. builds the branch's changed modules and their dependents on all 20 cores (pinned like the land; D730: this
#    only shows the change compiles, the land is the only timing measurement), printing module times for
#    information (devbuild.py; env DEVBUILD_CORES to use fewer cores, DEVBUILD_TIMEOUT);
# 2. runs rwcheck.py static on HEAD against <base>;
# both with the checker taken from <base> (git archive, as land.sh does: the land's code, no copy).
# It refuses to run while a land window (a launch-1 row of ~/fleet/sprint/rewrite/windows.tsv) is open. Exit non-zero on any
# rejection.
set -u
WT=$(cd "${1:-.}" && git rev-parse --show-toplevel) || exit 2
BASE=${2:-rewrite}
WINDOWS=${DEVBUILD_WINDOWS:-/home/doug/fleet/sprint/rewrite/windows.tsv}
now=$(date -u +%s)
if [ -f "$WINDOWS" ]; then
  while IFS=$'\t' read -r start end cores owner note; do
    case "$start" in ''|\#*) continue;; esac
    [ "$owner" = launch-1 ] || continue          # other rows are core reservations, not land windows
    s=$(date -u -d "$start" +%s 2>/dev/null) || continue
    e=$(date -u -d "$end" +%s 2>/dev/null) || continue
    if [ "$now" -ge "$s" ] && [ "$now" -lt "$e" ]; then
      echo "devbuild: land window open until $end ($owner: $note); run it after the window" >&2
      exit 3
    fi
  done < "$WINDOWS"
fi
CHK=$(mktemp -d) || exit 2
trap 'rm -rf "$CHK"' EXIT
git -C "$WT" archive "$BASE" tools/checks | tar -x -C "$CHK" || { echo "devbuild: cannot read $BASE:tools/checks" >&2; exit 2; }
rc=0
python3 "$CHK/tools/checks/devbuild.py" "$WT" "$BASE" || rc=1
t0=$(date +%s.%N)
python3 "$CHK/tools/checks/rwcheck.py" static "$WT" HEAD "$BASE" || rc=1
echo "devbuild: static $(echo "$(date +%s.%N) - $t0" | bc | cut -c1-5) s; verdict $([ $rc = 0 ] && echo PASS || echo REJECTED)"
exit $rc
