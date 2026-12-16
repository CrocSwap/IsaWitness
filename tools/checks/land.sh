#!/bin/bash
# SPDX-License-Identifier: Apache-2.0
# tools/checks/land.sh CANDIDATE [NOTE]  (D578/D993: the land of the rewrite; local only, nothing pushed, rule 1)
#
# Lands CANDIDATE (a branch or commit of the IsaWitness repo) onto refs/heads/main:
#   1. one land at a time (flock); the permanent land worktree ($WT) must be on `main` and clean;
#   2. D993: build & judge EVERY candidate in a separate scratch worktree ($SCRATCH) seeded from $WT's
#      .lake (hard-linked read-only .olean/.ilean/.c/.hash; real copies for in-place .trace/.json).
#      $WT and its build outputs are NEVER touched during a candidate build;
#   3. rwcheck.py land runs on $SCRATCH, with base = the old tip, using the checker AS COMMITTED AT THE OLD TIP
#      (a candidate cannot change the checks it is judged by; a change to tools/checks/ needs rule 4: Doug's yes,
#      and is landed only by the check owner, launch-1);
#   4. ADMITTED: refs/heads/main moves (update-ref, old value checked), $SCRATCH/.lake/build is locked a-w,
#      and $SCRATCH is atomically swapped in as $WT. REJECTED: $SCRATCH is deleted; $WT is untouched.
# Every land is logged in $LANDLOG. There is no flag that skips a check.
set -uo pipefail
# D801/D810: the enforcer marks land runs by the absolute path in the process args; re-exec under it.
[ "$0" = /home/doug/fleet/rw/land.sh ] || exec /home/doug/fleet/rw/land.sh "$@"
CAND=${1:?usage: land.sh CANDIDATE [NOTE]}
NOTE=${2:-}
REPO=/home/doug/fleet/repos/IsaWitness
WT=/home/doug/fleet/rw/IsaWitness-rewrite
SCRATCH=/home/doug/fleet/rw/IsaWitness-rewrite.scratch
LANDLOG=/home/doug/fleet/rw/lands.log
OWNER=launch-1-3b1d
exec 9> /home/doug/fleet/rw/land.lock
flock -w 480 9 || { echo "land.sh: lock busy >8 min (D2025: stay under runreq 10-min cap); retry"; exit 3; }  # D783: lands queue on the lock, no windows
cd "$WT" || exit 2
[ "$(git branch --show-current)" = main ] || { echo "land.sh: $WT is not on main"; exit 2; }
[ -z "$(git status --porcelain --untracked-files=no)" ] || { echo "land.sh: $WT has tracked changes"; exit 2; }
NEW=$(git rev-parse --verify -q "$CAND^{commit}") || { echo "land.sh: no commit $CAND"; exit 2; }
OLD=$(git rev-parse HEAD)
t0=$(date +%s)
verdict() { # result, detail
  local cur short
  cur=$(git -C "$REPO" rev-parse refs/heads/main)
  short=$(git -C "$REPO" rev-parse --short refs/heads/main)
  printf '%s\t%s\t%s\t%s\t%s\t%s s\t%s\t%s\n' "$(date -u +%FT%TZ)" "$CAND" "$OLD" "$cur" "$1" \
    "$(( $(date +%s) - t0 ))" "$2" "$NOTE" >> "$LANDLOG"
  echo "land.sh: $1 $CAND (main $short) $2"
}
# D993: always clean up scratch tree on exit/reject; keep $WT/.lake/build read-only (D925).
cleanup_scratch() {
  if [ -e "$SCRATCH" ]; then
    chmod -R u+w "$SCRATCH" 2>/dev/null || true
    rm -rf "$SCRATCH"
  fi
  git -C "$REPO" worktree prune 2>/dev/null || true
  [ -d "$WT/.lake/build" ] && chmod -R a-w "$WT/.lake/build" 2>/dev/null || true
  [ -d "$WT/model/.lake/build" ] && chmod -R a-w "$WT/model/.lake/build" 2>/dev/null || true
}
trap cleanup_scratch EXIT
# Clean any stale scratch dir from a prior killed run before starting.
if [ -e "$SCRATCH" ]; then
  chmod -R u+w "$SCRATCH" 2>/dev/null || true
  rm -rf "$SCRATCH"
  git -C "$REPO" worktree prune 2>/dev/null || true
fi
# Ensure $WT/.lake/build is read-only before seeding so hard-linked outputs are kernel-protected.
[ -d "$WT/.lake/build" ] && chmod -R a-w "$WT/.lake/build" 2>/dev/null || true
[ -d "$WT/model/.lake/build" ] && chmod -R a-w "$WT/model/.lake/build" 2>/dev/null || true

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

# D993: create scratch worktree at $OLD and merge $NEW inside $SCRATCH ($WT stays untouched).
git -C "$REPO" worktree add -q --detach "$SCRATCH" "$OLD" || { verdict REJECTED "cannot create scratch worktree at $OLD"; exit 2; }
cd "$SCRATCH" || { verdict REJECTED "cannot cd to $SCRATCH"; exit 2; }
if git merge-base --is-ancestor "$OLD" "$NEW"; then
  git merge -q --ff-only "$NEW" || { verdict REJECTED "fast-forward failed"; exit 1; }
else
  git -c user.name=$OWNER -c user.email=launch-1@fleet.local merge -q --no-ff --no-edit \
    -m "Land $CAND onto main" -m "Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>" "$NEW" \
    || { git merge --abort 2>/dev/null || true; verdict REJECTED "merge conflict"; exit 1; }
fi
CAND_HEAD=$(git rev-parse HEAD)
# Rule 4: the checks change only by a land of the check tool, from its owner. Judged on the merge RESULT (D801
# fix): a branch that merged an older rewrite carries an older tools/checks but changes nothing once merged.
if ! git diff --quiet "$OLD" "$CAND_HEAD" -- tools/checks; then
  others=$(git log --format=%an "$OLD..$NEW" -- tools/checks | grep -vx "$OWNER" | sort -u | tr '\n' ' ')
  [ -z "$others" ] || { verdict REJECTED "tools/checks changed by $others(rule 4: only $OWNER lands check changes)"; exit 1; }
fi

# D993: seed $SCRATCH/.lake (and model/.lake) from $WT via hard-links for rename-replaced outputs
# (.olean/.private/.server/.ilean/.ir/.c/.sig/.hash, kept a-w) and real copies for in-place files (.trace/.json/.log/.tsv).
seed_lake() {
  local src=$1 dst=$2
  [ -d "$src" ] || return 0
  cp -al "$src" "$dst"
  python3 - "$dst" <<'PY_SEED'
import os, shutil, stat, sys
root = sys.argv[1]
inplace_ext = (".trace", ".json", ".log", ".tsv")
for dirpath, _, filenames in os.walk(root):
    st = os.lstat(dirpath)
    if not (st.st_mode & stat.S_IWUSR):
        os.chmod(dirpath, stat.S_IMODE(st.st_mode) | stat.S_IWUSR)
    for fn in filenames:
        if not fn.endswith(inplace_ext):
            continue
        p = os.path.join(dirpath, fn)
        if os.path.islink(p):
            continue
        fst = os.lstat(p)
        if fst.st_nlink > 1:
            tmp = p + ".d993tmp"
            shutil.copy2(p, tmp)
            os.chmod(tmp, stat.S_IMODE(fst.st_mode) | stat.S_IWUSR)
            os.replace(tmp, p)
        elif not (fst.st_mode & stat.S_IWUSR):
            os.chmod(p, stat.S_IMODE(fst.st_mode) | stat.S_IWUSR)
PY_SEED
}
seed_lake "$WT/.lake" "$SCRATCH/.lake"
seed_lake "$WT/model/.lake" "$SCRATCH/model/.lake"

CHK=$(mktemp -d)
mkdir -p /home/doug/fleet/rw/land-store
git -C "$REPO" archive "$OLD" tools/checks | tar -x -C "$CHK"
python3 "$CHK/tools/checks/rwcheck.py" land "$REPO" "$SCRATCH" "$OLD" | tee /home/doug/fleet/rw/land-store/last.txt
rc=${PIPESTATUS[0]}
rm -rf "$CHK"
if [ "$rc" -eq 0 ]; then
  git -C "$REPO" update-ref -m "land $CAND" refs/heads/main "$CAND_HEAD" "$OLD" || { verdict REJECTED "main moved during the land"; exit 1; }
  # Lock $SCRATCH build outputs read-only (D925), re-bind to permanent worktree admin dir, and swap into $WT.
  [ -d "$SCRATCH/.lake/build" ] && chmod -R a-w "$SCRATCH/.lake/build" 2>/dev/null || true
  [ -d "$SCRATCH/model/.lake/build" ] && chmod -R a-w "$SCRATCH/model/.lake/build" 2>/dev/null || true
  WT_ADMIN="$REPO/.git/worktrees/IsaWitness-rewrite"
  SCRATCH_ADMIN="$REPO/.git/worktrees/$(basename "$SCRATCH")"
  cp -f "$SCRATCH_ADMIN/index" "$WT_ADMIN/index"
  printf 'ref: refs/heads/main\n' > "$WT_ADMIN/HEAD"
  cp -f "$WT/.git" "$SCRATCH/.git"
  cd /home/doug/fleet/rw
  OLD_WT="${WT}.old.$$"
  mv "$WT" "$OLD_WT" && mv "$SCRATCH" "$WT"
  chmod -R u+w "$OLD_WT" 2>/dev/null || true
  rm -rf "$OLD_WT"
  git -C "$REPO" worktree prune 2>/dev/null || true
  verdict ADMITTED "$(tail -1 /home/doug/fleet/rw/land-store/last.txt)"
  exit 0
fi
verdict REJECTED "$(grep -E '^REJECT' /home/doug/fleet/rw/land-store/last.txt | tr '\n' ';' | cut -c1-300)"
exit 1
