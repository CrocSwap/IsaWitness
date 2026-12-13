#!/bin/bash
# SPDX-License-Identifier: Apache-2.0
# tools/checks/land.sh CANDIDATE [NOTE]  (D578: the land of the rewrite; local only, nothing pushed, rule 1)
#
# Lands CANDIDATE (a branch or commit of the IsaWitness repo) onto refs/heads/rewrite:
#   1. one land at a time (flock); the land worktree must be on `rewrite` and clean;
#   2. fast-forward when CANDIDATE contains the rewrite tip, else a merge commit (a conflict rejects);
#   3. rwcheck.py land on the result, with base = the old tip, using the checker AS COMMITTED AT THE OLD TIP
#      (a candidate cannot change the checks it is judged by; a change to tools/checks/ needs rule 4: Doug's yes,
#      and is landed only by the check owner, launch-1);
#   4. the merge and the checks run on a detached HEAD; refs/heads/rewrite moves (update-ref, old value checked)
#      only after ADMITTED. REJECTED: the worktree returns to `rewrite`, which never moved.
# Every land is logged in $LANDLOG. There is no flag that skips a check.
set -uo pipefail
CAND=${1:?usage: land.sh CANDIDATE [NOTE]}
NOTE=${2:-}
REPO=/home/doug/fleet/repos/IsaWitness
WT=/home/doug/fleet/rw/IsaWitness-rewrite
LANDLOG=/home/doug/fleet/rw/lands.log
OWNER=launch-1-7837
exec 9> /home/doug/fleet/rw/land.lock
flock -n 9 || { echo "land.sh: another land is running"; exit 3; }
cd "$WT" || exit 2
[ "$(git branch --show-current)" = rewrite ] || { echo "land.sh: $WT is not on rewrite"; exit 2; }
[ -z "$(git status --porcelain --untracked-files=no)" ] || { echo "land.sh: $WT has tracked changes"; exit 2; }
NEW=$(git rev-parse --verify -q "$CAND^{commit}") || { echo "land.sh: no commit $CAND"; exit 2; }
OLD=$(git rev-parse HEAD)
t0=$(date +%s)
verdict() { # result, detail
  printf '%s\t%s\t%s\t%s\t%s\t%s s\t%s\t%s\n' "$(date -u +%FT%TZ)" "$CAND" "$OLD" "$(git rev-parse HEAD)" "$1" \
    "$(( $(date +%s) - t0 ))" "$2" "$NOTE" >> "$LANDLOG"
  echo "land.sh: $1 $CAND (rewrite $(git rev-parse --short HEAD)) $2"
}
# A candidate that touches the model, the vendored Sail library, a lakefile or the toolchain rebuilds a large
# cone (up to the whole model, all 20 cores): it lands only inside a launch-1 window of windows.tsv (D598).
WINDOWS=/home/doug/fleet/sprint/rewrite/windows.tsv
if ! git diff --quiet "$OLD" "$NEW" -- model vendor lakefile.toml lake-manifest.json lean-toolchain; then
  now=$(date -u +%s)
  inwin=$(awk -F'\t' -v now="$now" 'NR > 1 && $4 == "launch-1" {
      cmd = "date -u -d " $1 " +%s"; cmd | getline a; close(cmd)
      cmd = "date -u -d " $2 " +%s"; cmd | getline b; close(cmd)
      if (now >= a && now < b) print "yes" }' "$WINDOWS" | head -1)
  [ "$inwin" = yes ] || { verdict REJECTED "touches model/vendor/lakefile/toolchain: needs a launch-1 window in $WINDOWS"; exit 1; }
fi
# Rule 4: the checks change only by a land of the check tool, from its owner.
if ! git diff --quiet "$OLD" "$NEW" -- tools/checks; then
  others=$(git log --format=%an "$OLD..$NEW" -- tools/checks | grep -vx "$OWNER" | sort -u | tr '\n' ' ')
  [ -z "$others" ] || { verdict REJECTED "tools/checks changed by $others(rule 4: only $OWNER lands check changes)"; exit 1; }
fi
back() { git checkout -q -f rewrite; }
git checkout -q --detach "$OLD" || { verdict REJECTED "cannot detach at $OLD"; exit 2; }
if git merge-base --is-ancestor "$OLD" "$NEW"; then
  git merge -q --ff-only "$NEW" || { back; verdict REJECTED "fast-forward failed"; exit 1; }
else
  git -c user.name=$OWNER -c user.email=launch-1@fleet.local merge -q --no-ff --no-edit \
    -m "Land $CAND onto rewrite" -m "Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>" "$NEW" \
    || { git merge --abort; back; verdict REJECTED "merge conflict"; exit 1; }
fi
CAND_HEAD=$(git rev-parse HEAD)
CHK=$(mktemp -d)
mkdir -p /home/doug/fleet/rw/land-store
git archive "$OLD" tools/checks | tar -x -C "$CHK"
python3 "$CHK/tools/checks/rwcheck.py" land "$REPO" "$WT" "$OLD" | tee /home/doug/fleet/rw/land-store/last.txt
rc=${PIPESTATUS[0]}
rm -rf "$CHK"
if [ "$rc" -eq 0 ]; then
  git update-ref -m "land $CAND" refs/heads/rewrite "$CAND_HEAD" "$OLD" || { back; verdict REJECTED "rewrite moved during the land"; exit 1; }
  back
  verdict ADMITTED "$(tail -1 /home/doug/fleet/rw/land-store/last.txt)"
  exit 0
fi
back
verdict REJECTED "$(grep -E '^REJECT' /home/doug/fleet/rw/land-store/last.txt | tr '\n' ';' | cut -c1-300)"
exit 1
