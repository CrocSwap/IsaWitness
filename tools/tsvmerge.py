#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""git merge driver for append-only keyed registries, e.g. tools/d2049-witnesses.tsv (boss, rule 4: removes
friction; not a check: the registry checker still judges the merged file).

Rows are keyed by column 0 (the claim key; d2049_witness.lean allows one row per key); '#' comment lines are keyed by
their whole text. A 3-way merge per key: a row added, changed or removed on one side only takes that side (rows only
theirs has go after their predecessor in theirs and after the rows ours appended there, so two appends merge
as ours' rows then theirs'); a
row both sides made identical is kept once; a key both sides added or changed DIFFERENTLY is a CONFLICT (exit 1,
git-style markers around those rows only). A side that already holds a duplicate key, a repeated comment line or a
malformed row makes the driver refuse: it writes git's own 3-way text merge (git merge-file, with conflict markers) into the file and exits 1,
since git itself does not text-merge after a failing driver (it would leave ours, without markers).

Install once per repository (shared by its worktrees; land.sh's scratch merge reads it). Unset, git falls back to its
ordinary text merge, as before:
  git config merge.isaw-tsv.name "IsaWitness keyed registry 3-way row merge"
  git config merge.isaw-tsv.driver "python3 tools/tsvmerge.py %O %A %B"
usage: tsvmerge.py ANCESTOR OURS THEIRS  (the result is written to OURS)"""
import subprocess
import sys


class Refuse(Exception):
    pass


def parse(p):
    rows = {}
    for l in open(p, encoding="utf-8").read().splitlines():
        if not l.strip():
            continue
        if l.startswith("#"):
            k = ("#", l)
        else:
            f = l.split("\t")
            if len(f) < 3:
                raise Refuse("malformed row %r" % l[:80])
            k = ("row", f[0])
        if k in rows:
            raise Refuse("duplicate %s %r in one side" % ("comment line" if k[0] == "#" else "key", k[1]))
        rows[k] = l
    return rows


def merge(ro, ra, rb):
    keys = list(ra)
    prev = None
    for k in rb:
        if k not in keys:
            i = keys.index(prev) + 1 if prev in keys else 0
            while i < len(keys) and keys[i] not in rb and keys[i] not in ro:   # past rows only ours appended there
                i += 1
            keys.insert(i, k)
        prev = k
    keys += [k for k in ro if k not in keys]
    out, bad = [], []
    for k in keys:
        x, y, z = ro.get(k), ra.get(k), rb.get(k)
        if y == z: r = y
        elif y == x: r = z
        elif z == x: r = y
        else:
            bad.append(k[1])
            out += ["<<<<<<< ours"] + ([y] if y else []) + ["======="] + ([z] if z else []) + [">>>>>>> theirs"]
            continue
        if r is not None:
            out.append(r)
    return out, bad


if __name__ == "__main__":
    if len(sys.argv) != 4:
        sys.exit(__doc__)
    try:
        sides = [parse(a) for a in sys.argv[1:4]]
    except Refuse as e:
        # git does NOT text-merge after a failing driver: it leaves OURS in place without markers (reviewer-2 MED-1),
        # so write git's own 3-way text merge (with conflict markers) into OURS ourselves, then report the conflict.
        r = subprocess.run(["git", "merge-file", "-L", "ours", "-L", "base", "-L", "theirs",
                            sys.argv[2], sys.argv[1], sys.argv[3]])
        # reviewer-2 LOW-2: merge-file exits with its conflict count (<= 127), or negative (255) on its own error, which
        # leaves OURS unchanged
        if r.returncode < 0 or r.returncode > 127:
            print("tsvmerge: refused (%s); git merge-file failed (rc %d): OURS left unchanged, "
                  "resolve by hand" % (e, r.returncode),
                  file=sys.stderr)
        else:
            print("tsvmerge: refused (%s); wrote git's text merge%s into the file" %
                  (e, " with conflict markers" if r.returncode else ""), file=sys.stderr)
        sys.exit(1)
    out, bad = merge(*sides)
    with open(sys.argv[2], "w", encoding="utf-8") as f:
        f.write("".join(l + "\n" for l in out))
    for k in bad:
        print("tsvmerge: CONFLICT key %s: both sides added or changed it differently" % k, file=sys.stderr)
    sys.exit(1 if bad else 0)
