#!/bin/bash
# SPDX-License-Identifier: Apache-2.0
# tools/checks/land.sh [--dry-run] CANDIDATE [NOTE]  (D578/D993: the land of the rewrite; local only, nothing pushed, rule 1)
#
# Doug D2588 (constitution review): land = full Lake build of the exact commit + soundness/layering checks.
#   --dry-run runs the entire land path (lock, landcheck stamp, merge, admission hook, seed, build, every rwcheck
#   check) on CANDIDATE and stops before any ref update, printing the same verdict (logged as DRYRUN-*).
#   Seeding: when ~/fleet/rw/integ/IsaWitness is clean and its HEAD tree equals the candidate's merged tree, the
#   scratch .lake is seeded from that checkout (Lake traces still verify every module); otherwise from main's.
#   No launch-1 windows (D783) and no "only launch-1 changes tools/checks" rule.
#
# Lands CANDIDATE (a branch or commit of the IsaWitness repo) onto refs/heads/main:
#   1. one land at a time (flock); the permanent land worktree ($WT) must be on `main` and clean;
#   2. D993: build & judge EVERY candidate in a separate scratch worktree ($SCRATCH) seeded from $WT's
#      .lake (hard-linked read-only .olean/.ilean/.c/.hash; real copies for in-place .trace/.json; no *.setup.json, D4708).
#      $WT and its build outputs are NEVER touched during a candidate build;
#   3. rwcheck.py land runs on $SCRATCH, with base = the old tip, using the checker AS COMMITTED AT THE OLD TIP
#      (a candidate cannot change the checks it is judged by; who may change tools/checks/: D4721 below);
#   4. ADMITTED: refs/heads/main moves (update-ref, old value checked), $SCRATCH/.lake/build is locked a-w,
#      and $SCRATCH is atomically swapped in as $WT. REJECTED: $SCRATCH is deleted; $WT is untouched.
# Every land is logged in $LANDLOG. There is no flag that skips a check.
# D2438 (Doug, rule 4): (1) column 9 of each $LANDLOG row = per-phase wall seconds (land.sh phases, then rwcheck's own
# 'phase times' fact when the checker prints one); (2) the tree that goes away (old $WT after ADMITTED, $SCRATCH after
# REJECTED) is renamed to a unique path while the lock is held and deleted AFTER the lock is released; a CLEANUP row
# records that delete. Verdicts and checks are unchanged.
# D2441 (Doug, rule 4): (7) the admission hook (isaw-admit, R0-R2) runs on OLD..merge BEFORE the build, the same
# installed program that judges update-ref, so an ownership refusal no longer costs a full build; and a refused
# update-ref logs the hook's own lines instead of 'main moved'. (6) is in rwcheck.py (stop after a static reject).
# D4616 (Doug): (1) the old checkout is KEPT after ADMITTED, as $KEEP/<commit> (read-only, without a live .git, its admin files
# beside it as <commit>.admin); its build files stay shared with $WT by hard links, so it costs what changed and the trace files. land.sh never
# deletes a kept checkout or an *.old.*. (2) $SWAP is written before main moves and removed after the swap: if a land is
# interrupted in between, the next run (also a --dry-run) finishes the swap first and logs it as REPAIRED; `land.sh --repair` does
# only that. A commit that is already on main is not landed again (NOTHING-TO-LAND). Checks and verdicts are unchanged.
# D4708 (boss): Lake only writes *.setup.json (the arguments of one lean call, about 5.4 GiB in all) and never needs them again: a new
# tree does not take them over, and its own go after the check and before main moves. Checks and verdicts are unchanged.
# TO DELETE a kept checkout X: find X -type d -exec chmod u+w {} + ; rm -rf X   Never `chmod -R u+w X`: its files are shared with $WT.
set -uo pipefail
# D801/D810: the enforcer marks land runs by the absolute path in the process args; re-exec under it.
[ "$0" = /home/doug/fleet/rw/land.sh ] || exec /home/doug/fleet/rw/land.sh "$@"
# D2718: keep the whole land (including semantic checks) under the fleet cap.
if [[ $(</proc/self/cgroup) != */fleet.slice/fleet-land.slice/* ]]; then
  exec systemd-run --user --scope --quiet --slice=fleet-land.slice /bin/bash "$0" "$@"
fi
DRY=""
if [ "${1:-}" = --dry-run ]; then DRY=1; shift; fi
CAND=${1:?usage: land.sh [--dry-run] CANDIDATE [NOTE]}
NOTE=${2:-}
REPO=/home/doug/fleet/repos/IsaWitness
WT=/home/doug/fleet/rw/IsaWitness-rewrite
SCRATCH=/home/doug/fleet/rw/IsaWitness-rewrite.scratch
LANDLOG=/home/doug/fleet/rw/lands.log
KEEP=/home/doug/fleet/rw/IsaWitness-kept
SWAP=/home/doug/fleet/rw/land.swap
WT_ADMIN="$REPO/.git/worktrees/IsaWitness-rewrite"
SCRATCH_ADMIN="$REPO/.git/worktrees/$(basename "$SCRATCH")"
OWNER=launch-1-3b1d
TP=$(date +%s.%N); PH=""; CHECKED=""; DOOMED=""
ph() { local t; t=$(date +%s.%N); PH="$PH${PH:+ }$1=$(awk -v a="$TP" -v b="$t" 'BEGIN{printf "%.1f", b-a}')"; TP=$t; }  # D2438(1)
exec 9> /home/doug/fleet/rw/land.lock
flock -w 480 9 || { echo "land.sh: lock busy >8 min; retry"; exit 3; }  # D783: lands queue on the lock, no windows
ph lock
# D4616: from "main has moved" to "old checkout kept". Every step can be repeated, so a new run can finish an interrupted one.
finish_swap() { # OLD commit
  local old=$1 k old_wt="${WT}.old.$1" f tmp
  k="$KEEP/$old"
  mkdir -p "$KEEP" || return 1
  if [ ! -e "$k" ] && [ ! -e "$old_wt" ]; then              # the old checkout still stands at $WT
    if [ ! -e "$k.admin" ]; then                            # its own HEAD and index, before they are overwritten
      rm -rf "$k.admin.tmp"; mkdir "$k.admin.tmp" && cp -p "$WT_ADMIN/index" "$k.admin.tmp/index" \
        && printf '%s\n' "$old" > "$k.admin.tmp/HEAD" && mv "$k.admin.tmp" "$k.admin" || return 1
    fi
    [ -d "$SCRATCH/.lake/build" ] && chmod -R a-w "$SCRATCH/.lake/build" 2>/dev/null
    [ -d "$SCRATCH/model/.lake/build" ] && chmod -R a-w "$SCRATCH/model/.lake/build" 2>/dev/null
    [ -d "$SCRATCH" ] && [ -f "$SCRATCH_ADMIN/index" ] || return 1
    cp -f "$SCRATCH_ADMIN/index" "$WT_ADMIN/index.d4616" && mv -f "$WT_ADMIN/index.d4616" "$WT_ADMIN/index" || return 1
    printf 'ref: refs/heads/main\n' > "$WT_ADMIN/HEAD.d4616" && mv -f "$WT_ADMIN/HEAD.d4616" "$WT_ADMIN/HEAD" || return 1
    mv -T "$WT" "$old_wt" || return 1
  fi
  if [ ! -e "$WT" ]; then
    [ -d "$SCRATCH" ] || return 1
    printf 'gitdir: %s\n' "$WT_ADMIN" > "$SCRATCH/.git" || return 1
    mv -T "$SCRATCH" "$WT" || return 1
  fi
  if [ -e "$old_wt" ]; then
    # the kept tree must not reach the live admin folder, and no file that both trees share may be writable
    if [ -e "$old_wt/.git" ]; then mv -f "$old_wt/.git" "$k.admin/dotgit" || return 1; fi
    while IFS= read -r -d '' f; do
      tmp="$f.d4616tmp"; cp -p "$f" "$tmp" && mv -f "$tmp" "$f" || return 1
    done < <(find "$old_wt" -type f -links +1 -perm /222 -print0)
    find "$old_wt" -type f -perm /222 -exec chmod a-w {} + || return 1
    mv -T "$old_wt" "$k" || return 1                        # before its top folder becomes read-only
  fi
  find "$k" -type d -perm /222 -exec chmod a-w {} + || return 1
  git -C "$REPO" worktree prune 2>/dev/null || true
}
if [ -e "$SWAP" ]; then
  read -r S_OLD S_NEW < "$SWAP"; S_CUR=$(git -C "$REPO" rev-parse refs/heads/main)
  if [ "$S_CUR" = "$S_OLD" ] && [ "$S_OLD" != "$S_NEW" ] && [ -d "$WT" ] && [ ! -e "$WT.old.$S_OLD" ]; then
    rm -f "$SWAP"; echo "land.sh: an earlier land stopped before main moved; nothing to repair"
  elif [ "$S_CUR" = "$S_NEW" ] && [ "$S_OLD" != "$S_NEW" ]; then
    finish_swap "$S_OLD" || { echo "land.sh: cannot finish the interrupted swap $S_OLD -> $S_NEW; nothing deleted, see $SWAP"; exit 2; }
    printf '%s\t%s\t%s\t%s\tREPAIRED\t0 s\tadmitted land was interrupted; swap finished by this run\t%s\t-\n' \
      "$(date -u +%FT%TZ)" "$S_NEW" "$S_OLD" "$S_CUR" "$NOTE" >> "$LANDLOG"
    rm -f "$SWAP"; echo "land.sh: finished the interrupted swap $S_OLD -> $S_NEW"
  else
    echo "land.sh: $SWAP names $S_OLD -> $S_NEW, but main is $S_CUR: somebody else moved main or the checkouts. Nothing is changed or deleted."
    echo "land.sh: a person must compare main, $WT, $WT.old.*, $SCRATCH and $KEEP, then remove $SWAP; no land runs before that"; exit 2
  fi
fi
if [ "$CAND" = --repair ]; then echo "land.sh: repair done"; exit 0; fi   # only finishes an interrupted swap, lands nothing
[ ! -e "$KEEP/$(git -C "$REPO" rev-parse refs/heads/main)" ] || { echo "land.sh: a kept checkout of the present main exists already in $KEEP; stop"; exit 2; }
cd "$WT" || exit 2
[ "$(git branch --show-current)" = main ] || { echo "land.sh: $WT is not on main"; exit 2; }
[ -z "$(git status --porcelain --untracked-files=no)" ] || { echo "land.sh: $WT has tracked changes"; exit 2; }
NEW=$(git rev-parse --verify -q "$CAND^{commit}") || { echo "land.sh: no commit $CAND"; exit 2; }
OLD=$(git rev-parse HEAD)
t0=$(date +%s)
# D2452 (Doug, rule 3 charter-named exception): refuse any candidate without a valid landcheck PASS stamp
# for this exact commit and main's committed checker (seconds-cheap; run tools/checks/landcheck <branch> first).
LANDCHECK_DIR=${LANDCHECK_DIR:-/home/doug/fleet/rw/land-store/landcheck}
verdict() { # result, detail
  local cur short
  cur=$(git -C "$REPO" rev-parse refs/heads/main)
  short=$(git -C "$REPO" rev-parse --short refs/heads/main)
  local rp=""
  [ -n "$CHECKED" ] && rp=$(sed -n 's/^  phase times: //p' /home/doug/fleet/rw/land-store/last.txt | tail -1)
  local res=$1
  [ -n "$DRY" ] && res="DRYRUN-$1"
  printf '%s\t%s\t%s\t%s\t%s\t%s s\t%s\t%s\t%s\n' "$(date -u +%FT%TZ)" "$CAND" "$OLD" "$cur" "$res" \
    "$(( $(date +%s) - t0 ))" "$2" "$NOTE" "$PH${rp:+ | rwcheck: $rp}" >> "$LANDLOG"
  echo "land.sh: $res $CAND (main $short) $2"
}
# D993: always clean up scratch tree on exit/reject; keep $WT/.lake/build read-only (D925).
# D2438(2): under the lock, only RENAME the doomed trees (old $WT, $SCRATCH) to unique paths; release the lock; then delete.
# The next land can start at once: it never sees $SCRATCH, and it never touches a *.rej.PID of a live PID (D4616: the old $WT is kept, not deleted).
cleanup_scratch() {
  # D4616: main may have moved and the swap is not finished: the scratch tree is the only new checkout, keep it for the next run
  if [ -e "$SWAP" ] && [ "$(git -C "$REPO" rev-parse refs/heads/main)" != "$OLD" ]; then exec 9>&-; return; fi
  rm -f "$SWAP"
  if [ -e "$SCRATCH" ]; then
    mv "$SCRATCH" "$SCRATCH.rej.$$" && DOOMED="$DOOMED $SCRATCH.rej.$$"
  fi
  git -C "$REPO" worktree prune 2>/dev/null || true
  [ -d "$WT/.lake/build" ] && chmod -R a-w "$WT/.lake/build" 2>/dev/null || true
  [ -d "$WT/model/.lake/build" ] && chmod -R a-w "$WT/model/.lake/build" 2>/dev/null || true
  exec 9>&-                                    # D2438(2): release the land lock before the slow delete
  local tc d pid gone=""
  tc=$(date +%s.%N)
  # stale trees of earlier land runs whose process is gone (killed mid-delete): delete them too
  for d in "$SCRATCH".rej.*; do                             # D4616: never an *.old.*
    [ -e "$d" ] || continue; pid=${d##*.}
    case $pid in ''|*[!0-9]*) continue;; esac
    [ "$pid" = $$ ] && continue
    # reviewer-2 LOW-1: a reused PID (not land.sh) does not protect a stale tree
    grep -qa land.sh /proc/$pid/cmdline 2>/dev/null || DOOMED="$DOOMED $d"
  done
  for d in $DOOMED; do
    [ -e "$d" ] || continue
    # splice-eb69 D2438(2) fix: directories only (never chmod hardlinked regular files shared with live $WT)
    find "$d" -type d -exec chmod u+w {} + 2>/dev/null || true
    rm -rf "$d"; gone="$gone ${d##*/}"
  done
  if [ -n "$gone" ]; then
    printf '%s\t%s\t%s\t%s\t%s\t%s s\t%s\t%s\t%s\n' "$(date -u +%FT%TZ)" "$CAND" "$OLD" \
      "$(git -C "$REPO" rev-parse refs/heads/main)" CLEANUP \
      "$(awk -v a="$tc" -v b="$(date +%s.%N)" 'BEGIN{printf "%.0f", b-a}')" "deleted after lock release:$gone" "$NOTE" \
      "cleanup=$(awk -v a="$tc" -v b="$(date +%s.%N)" 'BEGIN{printf "%.1f", b-a}')" >> "$LANDLOG"
  fi
}
trap cleanup_scratch EXIT
# A stale scratch dir from a prior killed run: rename it away now, delete it after the lock is released.
if [ -e "$SCRATCH" ]; then
  mv "$SCRATCH" "$SCRATCH.rej.$$" && DOOMED="$DOOMED $SCRATCH.rej.$$"
  git -C "$REPO" worktree prune 2>/dev/null || true
fi
# Ensure $WT/.lake/build is read-only before seeding so hard-linked outputs are kernel-protected.
[ -d "$WT/.lake/build" ] && chmod -R a-w "$WT/.lake/build" 2>/dev/null || true
[ -d "$WT/model/.lake/build" ] && chmod -R a-w "$WT/model/.lake/build" 2>/dev/null || true

# Doug D2588 (D783: no windows): model/vendor/lakefile/toolchain changes land like any other change.
# D2452: verify PASS stamp using OLD's committed tools/checks/landcheck (if present at OLD).
# UNTRUSTED prefilter only (reviewer-2 LOW-1): full land still runs every check below.
if git -C "$REPO" cat-file -e "$OLD:tools/checks/landcheck" 2>/dev/null; then
  LC_TMP=$(mktemp)
  git -C "$REPO" show "$OLD:tools/checks/landcheck" > "$LC_TMP"
  if ! lc_out=$(python3 "$LC_TMP" --verify "$NEW" "$OLD" --repo "$REPO" --stamp-dir "$LANDCHECK_DIR" 2>&1); then
    rm -f "$LC_TMP"
    verdict REJECTED "landcheck (D2452): ${lc_out} — run tools/checks/landcheck $CAND"
    exit 1
  fi
  rm -f "$LC_TMP"
fi
ph pre

# D993: create scratch worktree at $OLD and merge $NEW inside $SCRATCH ($WT stays untouched).
git -C "$REPO" worktree add -q --detach "$SCRATCH" "$OLD" || { verdict REJECTED "cannot create scratch worktree at $OLD"; exit 2; }
cd "$SCRATCH" || { verdict REJECTED "cannot cd to $SCRATCH"; exit 2; }
ph wtadd
if git merge-base --is-ancestor "$OLD" "$NEW"; then
  git merge -q --ff-only "$NEW" || { verdict REJECTED "fast-forward failed"; exit 1; }
else
  git -c user.name=$OWNER -c user.email=launch-1@fleet.local merge -q --no-ff --no-edit \
    -m "Land $CAND onto main" -m "Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>" "$NEW" \
    || { git merge --abort 2>/dev/null || true; verdict REJECTED "merge conflict"; exit 1; }
fi
CAND_HEAD=$(git rev-parse HEAD)
# D4616: nothing new: do not build, swap or keep anything (OLD and NEW in $SWAP must always differ); a dry run still checks main itself
if [ "$CAND_HEAD" = "$OLD" ] && [ -z "$DRY" ]; then verdict NOTHING-TO-LAND "$CAND is already on main"; exit 0; fi
# tools/checks changes (D4721, Doug's rule 4): what a land checks or refuses changes only with Doug's yes; pure mechanics of the
# land need a reader and boss's reading. Anyone may bring the change (D2588); OLD's checker judges it.
ph merge
# D2441 (7): the hook's verdict on this exact update, before any build (it runs again, enforcing, at update-ref)
HOOK=$(git -C "$REPO" config --get core.hooksPath)/reference-transaction
if [ -x "$HOOK" ]; then
  if ! adm=$(python3 "$HOOK" "$OLD" "$CAND_HEAD" --repo "$REPO" 2>&1); then
    verdict REJECTED "isaw-admit (pre-build, D2441): $(printf '%s\n' "$adm" | grep 'REFUSED' | tr '\n' ';' | cut -c1-300)"; exit 1
  fi
fi
ph admit
# reviewer-2 LOW (aed0ec3ac): name the installed hook in column 9, so drift from tools/checks/isaw-admit.py shows
[ -f "$HOOK" ] && PH="$PH hook=$(sha256sum "$HOOK" | cut -c1-12)"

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
        if fn.endswith(".setup.json"):   # D4708: Lake only writes these; removes the name in the new tree, never the file of $WT
            os.unlink(p)
            continue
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
# Doug D2588: seed from the shared integ checkout when it is clean and its HEAD is the candidate commit (or has
# exactly the merged tree), so a candidate already built there is not built twice. Lake's traces still decide what
# is up to date: anything that differs (e.g. a merge with newer main) is rebuilt.
INTEG=/home/doug/fleet/rw/integ/IsaWitness
SEED="$WT"
IHEAD=$(git -C "$INTEG" rev-parse -q --verify HEAD 2>/dev/null)
if [ -d "$INTEG/.lake" ] && [ -n "$IHEAD" ] && [ -z "$(git -C "$INTEG" status --porcelain --untracked-files=no 2>/dev/null)" ] \
   && { [ "$IHEAD" = "$NEW" ] || [ "$(git -C "$INTEG" rev-parse "$IHEAD^{tree}")" = "$(git rev-parse 'HEAD^{tree}')" ]; }; then
  SEED="$INTEG"
fi
seed_lake "$SEED/.lake" "$SCRATCH/.lake"
seed_lake "$SEED/model/.lake" "$SCRATCH/model/.lake"
PH="$PH seedfrom=$([ "$SEED" = "$INTEG" ] && echo integ || echo main)"
ph seed

CHK=$(mktemp -d)
mkdir -p /home/doug/fleet/rw/land-store
git -C "$REPO" archive "$OLD" tools/checks | tar -x -C "$CHK"
python3 "$CHK/tools/checks/rwcheck.py" land "$REPO" "$SCRATCH" "$OLD" | tee /home/doug/fleet/rw/land-store/last.txt
rc=${PIPESTATUS[0]}
rm -rf "$CHK"
CHECKED=1; ph check
if [ -n "$DRY" ]; then                         # Doug D2588: stop before any ref update; same verdict
  if [ "$rc" -eq 0 ]; then
    verdict ADMITTED "$(tail -1 /home/doug/fleet/rw/land-store/last.txt) (dry run: main not moved)"; exit 0
  fi
  verdict REJECTED "$(grep -E '^REJECT' /home/doug/fleet/rw/land-store/last.txt | tr '\n' ';' | cut -c1-300) (dry run)"; exit 1
fi
if [ "$rc" -eq 0 ]; then
  # D4708: the build wrote new *.setup.json; neither the new checkout nor a later kept one keeps them
  for d in "$SCRATCH/.lake/build" "$SCRATCH/model/.lake/build"; do
    [ ! -d "$d" ] || find "$d" -type f -name '*.setup.json' -delete || { verdict REJECTED "cannot remove setup files in $d"; exit 1; }
  done
  printf '%s %s\n' "$OLD" "$CAND_HEAD" > "$SWAP.tmp" && mv -f "$SWAP.tmp" "$SWAP" || { verdict REJECTED "cannot write $SWAP"; exit 2; }
  if ! upd=$(git -C "$REPO" update-ref -m "land $CAND" refs/heads/main "$CAND_HEAD" "$OLD" 2>&1); then
    # D4616: cleanup_scratch removes $SWAP when main is still at OLD
    # D2441 (7): say which: the hook refused (main still at OLD) or main really moved
    if [ "$(git -C "$REPO" rev-parse refs/heads/main)" = "$OLD" ]; then
      verdict REJECTED "update-ref refused (hook): $(printf '%s\n' "$upd" | grep -E 'REFUSED|error|fatal' | tr '\n' ';' | cut -c1-300)"
    else
      verdict REJECTED "main moved during the land"
    fi
    exit 1
  fi
  cd /home/doug/fleet/rw
  if ! finish_swap "$OLD"; then
    verdict ADMITTED "SWAP NOT FINISHED: main moved, nothing deleted; run land.sh --repair"; exit 2
  fi
  ph swap
  verdict ADMITTED "$(tail -1 /home/doug/fleet/rw/land-store/last.txt)"
  rm -f "$SWAP"                                # D4616: only after the verdict is logged
  exit 0
fi
verdict REJECTED "$(grep -E '^REJECT' /home/doug/fleet/rw/land-store/last.txt | tr '\n' ';' | cut -c1-300)"
exit 1
