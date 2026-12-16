#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""IsaWitness admission check (Doug YES, boss 14:14Z D1887; owner sve-c; installed by launch-1 as the
reference-transaction hook of ~/fleet/repos/IsaWitness). Enforcing (D527): any update of refs/heads/main
from OLD to NEW is refused unless every rule holds. There is no flag that skips a rule.

Read from the OLD tip (a candidate cannot change the rules it is judged by):
  signed set (boss 14:24Z; Doug D593/D613/D651; burn-3 HIGH-1): every file named in any
                         docs/statements/**/SHA256SUMS outside pinned/ (relative to its directory; a named
                         `X.lean` is committed as `X.lean.txt`), every such SHA256SUMS, PINNED.txt and the
                         pinned/<path>.txt files it names, the statement files of SIGNED-REFSET.tsv (first
                         column), and docs/statements/check-signed.sh. REFSET itself is not signed (its
                         module column is filled in).
  check-signed:          OLD's docs/statements/check-signed.sh is run on NEW's docs/statements (when the
                         land changes that tree); a non-zero exit refuses the land.
  tools/isaw-owners.tsv  pattern<TAB>lanes<TAB>note
                         pattern: a path, a directory prefix ending in `/`, or an fnmatch glob;
                         lanes: comma list of agent roles (author name without the -xxxx suffix).
                         The LAST matching row decides (later, more specific rows override earlier
                         prefixes); a path no row matches falls back to its creator lane.
SHA256SUMS, SIGNED-REFSET.tsv and the owners table must exist at OLD; otherwise every update is refused.

Rules on OLD..NEW:
  R0  NEW is a descendant of OLD (no history rewrite), and main is not deleted.
  R1  every file that exists at OLD and is modified, retyped or deleted (renames count as deletions):
      - a signed file: refused;
      - else a pure tail append (OLD's bytes are a prefix of NEW's, D1486): allowed;
      - else every author of a commit in OLD..NEW that changed the file (each non-merge commit touching
        it, and each merge whose version of the file differs from every parent's) must be an owner:
        the integrator launch-1, plus the lanes
        of the last matching owners row, or, when no row matches, the lane that created the file (its
        first adding commit's author).
  R2  no line added to a .lean file (comments, string, raw-string and char literals excluded) contains
      the word sorry, sorryAx, admit, axiom, opaque, implemented_by, extern, native_decide or unsafe.
Changing check-signed.sh or an existing signed set needs Doug's explicit yes: launch-1 lands that one
update with the hook removed, then reinstalls the pinned copy, and the land is logged. A land may add a
new docs/statements/<dir>/SHA256SUMS (an addition); it is a claim only until Doug signs it by D-number:
signature authority is the D-numbers, not file presence.
Lane = commit author with the -xxxx agent suffix stripped (boss 14:24Z). Authors are self-declared
(every agent runs as the same uid), so R1 stops honest overreach; it does not stop a lane that forges
another lane's author name.

Usage: isaw-admit.py OLD NEW [--repo DIR]   (exit 0 admitted, 1 refused, 2 error)
       as a hook: reads `<old> <new> <ref>` lines on stdin when argv[1] is a reference-transaction state.
"""
import fnmatch, os, re, subprocess, sys, time

ZERO = "0" * 40
REF = "refs/heads/main"
INTEGRATOR = "launch-1"
SUMS_T, REFSET_T, OWNERS_T = "docs/statements/SHA256SUMS", "docs/statements/SIGNED-REFSET.tsv", "tools/isaw-owners.tsv"
TOKEN_RE = re.compile(r"\b(sorry|sorryAx|admit|axiom|opaque|implemented_by|extern|native_decide|unsafe)\b")
CHAR_RE = re.compile(r"'(?:\\(?:x[0-9a-fA-F]{2}|u\{[0-9a-fA-F]+\}|.)|[^\\'\n])'")
IDENT_CH = re.compile(r"[\w'.!?\u0080-\uffff]")
OWNERS_HDR = "pattern\tlanes"


def git(repo, *args, text=True):
    r = subprocess.run(["git", "-C", repo, *args], capture_output=True, text=text)
    if r.returncode != 0:
        raise RuntimeError(f"git {' '.join(args)}: {r.stderr.strip() if text else r.stderr}")
    return r.stdout


def lane(author):
    return re.sub(r"-[0-9a-f]{4}$", "", author.strip())


def read_table(repo, rev, path, ncols):
    try:
        txt = git(repo, "show", f"{rev}:{path}")
    except RuntimeError:
        return None
    lines = txt.splitlines()
    if path == OWNERS_T and (not lines or not lines[0].startswith(OWNERS_HDR)):
        raise ValueError(f"{path}: first line must be the header {OWNERS_HDR!r}<TAB>note")
    rows = []
    for ln in lines[1:]:
        if ln.strip() and not ln.startswith("#"):
            c = ln.split("\t")
            if len(c) < ncols:
                raise ValueError(f"{path}: bad row {ln!r}")
            rows.append(c)
    return rows


STMT, CHECKER, PINNED = "docs/statements/", "docs/statements/check-signed.sh", "docs/statements/PINNED.txt"


def signed_set(repo, rev):
    """The signed files at rev (None when SHA256SUMS or SIGNED-REFSET.tsv is missing)."""
    try:
        git(repo, "cat-file", "-e", f"{rev}:{SUMS_T}")
        refset = git(repo, "show", f"{rev}:{REFSET_T}")
    except RuntimeError:
        return None
    out = {CHECKER, PINNED}
    tree = git(repo, "ls-tree", "-r", "--name-only", rev, "--", STMT).splitlines()
    for man in tree:
        if man.endswith("/SHA256SUMS") and not man.startswith(STMT + "pinned/"):
            out.add(man)
            d = man[: -len("SHA256SUMS")]
            for ln in git(repo, "show", f"{rev}:{man}").splitlines():
                parts = ln.split(None, 1)
                if len(parts) == 2 and re.fullmatch(r"[0-9a-f]{64}", parts[0]):
                    name = d + parts[1].strip().lstrip("*")
                    out.add(name + ".txt" if name.endswith(".lean") else name)
    try:
        for ln in git(repo, "show", f"{rev}:{PINNED}").splitlines():
            parts = ln.split()
            if ln.strip() and not ln.startswith("#") and len(parts) >= 3:
                out.add(f"{STMT}pinned/{parts[2]}.txt")
    except RuntimeError:
        pass
    for ln in refset.splitlines():
        if ln.strip() and not ln.startswith("#"):
            out.add(ln.split("\t")[0].strip())
    return out


def check_signed(repo, old, new):
    """OLD's check-signed.sh on NEW's docs/statements; [] when it passes or the tree is unchanged."""
    import tempfile
    if git(repo, "rev-parse", f"{old}:{STMT}").strip() == git(repo, "rev-parse", f"{new}:{STMT}").strip():
        return []
    try:
        script = git(repo, "show", f"{old}:{CHECKER}", text=False)
    except RuntimeError:
        return [f"check-signed: {CHECKER} missing at {old[:11]}"]
    with tempfile.TemporaryDirectory(prefix="isaw-admit-") as td:
        arch = subprocess.run(["git", "-C", repo, "archive", new, STMT], capture_output=True)
        if arch.returncode:
            return [f"check-signed: git archive failed: {arch.stderr.decode()[:200]}"]
        subprocess.run(["tar", "-x", "-C", td], input=arch.stdout, check=True)
        chk = os.path.join(td, CHECKER)
        with open(chk, "wb") as f:
            f.write(script)
        r = subprocess.run(["sh", chk], capture_output=True, text=True, timeout=60)
    if r.returncode:
        return [f"check-signed: {old[:11]}'s check-signed.sh fails on the new docs/statements "
                f"(rc {r.returncode}): {(r.stdout + r.stderr).strip()[-300:]}"]
    return []


def matches(pattern, path):
    if pattern.endswith("/"):
        return path.startswith(pattern)
    if any(ch in pattern for ch in "*?["):
        return fnmatch.fnmatchcase(path, pattern)
    return path == pattern


def lean_code_lines(src):
    """Line numbers (1-based) of src whose code part (comments, docstrings, strings removed) has a token."""
    out, i, n, line, depth = set(), 0, len(src), 1, 0
    buf = []
    while i < n:
        c = src[i]
        if depth:
            if src.startswith("/-", i):
                depth += 1; i += 2; continue
            if src.startswith("-/", i):
                depth -= 1; i += 2; continue
            if c == "\n":
                line += 1
            i += 1; continue
        if src.startswith("/-", i):
            depth = 1; i += 2; continue
        if src.startswith("--", i):
            while i < n and src[i] != "\n":
                i += 1
            continue
        if c == "'" and not (i and IDENT_CH.match(src[i - 1])):
            m = CHAR_RE.match(src, i)
            if m:
                buf.append(" "); i = m.end(); continue
        if c == "r" and not (i and IDENT_CH.match(src[i - 1])):
            m = re.match(r'r(#*)"', src[i:i + 40])
            if m:
                close = '"' + m[1]
                j = src.find(close, i + m.end())
                j = n if j < 0 else j + len(close)
                line += src.count("\n", i, j); i = j; continue
        if c == '"':
            i += 1
            while i < n and src[i] != '"':
                if src[i] == "\\":
                    i += 1
                elif src[i] == "\n":
                    line += 1
                i += 1
            i += 1; continue
        if c == "\n":
            if TOKEN_RE.search("".join(buf)):
                out.add(line)
            buf = []; line += 1; i += 1; continue
        buf.append(c); i += 1
    if TOKEN_RE.search("".join(buf)):
        out.add(line)
    return out


def added_lines(repo, old, new, path):
    """New-side line numbers added by OLD..NEW in path."""
    diff = git(repo, "diff", "-U0", "--no-color", "--no-ext-diff", old, new, "--", path)
    out = set()
    for m in re.finditer(r"^@@ -\S+ \+(\d+)(?:,(\d+))? @@", diff, re.M):
        start, cnt = int(m[1]), int(m[2] if m[2] is not None else 1)
        out.update(range(start, start + cnt))
    return out


def admit(repo, old, new):
    v = []
    if new == ZERO:
        return ["R0: refs/heads/main may not be deleted"]
    if old == ZERO:
        return ["R0: refs/heads/main may not be created by a land"]
    if subprocess.run(["git", "-C", repo, "merge-base", "--is-ancestor", old, new]).returncode != 0:
        return [f"R0: {new[:11]} does not descend from {old[:11]} (history rewrite)"]
    signed = signed_set(repo, old)
    owners = read_table(repo, old, OWNERS_T, 2)
    if signed is None or owners is None:
        return [f"tables missing at {old[:11]}: {SUMS_T}, {REFSET_T} and {OWNERS_T} must exist (land them first)"]
    v += check_signed(repo, old, new)
    changes = git(repo, "diff", "--name-status", "--no-renames", "-z", old, new).split("\0")
    pairs = list(zip(changes[0::2], changes[1::2]))
    creators = {}
    for st, path in pairs:
        if st[0] in "MDT":
            if path in signed:
                v.append(f"R1: {path}: signed file {'deleted' if st[0] == 'D' else 'modified'}")
                continue
            if st[0] == "M":
                ob = git(repo, "cat-file", "blob", f"{old}:{path}", text=False)
                nb = git(repo, "cat-file", "blob", f"{new}:{path}", text=False)
                if nb.startswith(ob):
                    pass   # D1486 pure tail append; added lines still face R2
                else:
                    v += owner_check(repo, old, new, path, owners, creators)
            else:
                v += owner_check(repo, old, new, path, owners, creators)
        if st[0] in "AMT" and path.endswith(".lean"):
            src = git(repo, "cat-file", "blob", f"{new}:{path}", text=False).decode("utf-8", "replace")
            bad = sorted(lean_code_lines(src) & added_lines(repo, old, new, path))
            for ln in bad[:5]:
                tok = TOKEN_RE.search(src.splitlines()[ln - 1]) if ln <= len(src.splitlines()) else None
                v.append(f"R2: {path}:{ln}: added Lean uses {tok[0] if tok else 'a forbidden token'}")
            if len(bad) > 5:
                v.append(f"R2: {path}: {len(bad) - 5} more added lines with forbidden tokens")
    return v


def owner_check(repo, old, new, path, owners, creators):
    authors = {lane(a) for a in git(repo, "log", "--no-merges", "--format=%an", f"{old}..{new}", "--", path).splitlines() if a}
    # a merge whose version of the file differs from every parent's changed it itself (burn-3 LOW-1)
    for ln in git(repo, "log", "--merges", "--format=%H %P\t%an", f"{old}..{new}", "--", path).splitlines():
        hp, an = ln.split("\t", 1)
        h, *parents = hp.split()
        blob = lambda c: subprocess.run(["git", "-C", repo, "rev-parse", "-q", "--verify", f"{c}:{path}"],
                                        capture_output=True, text=True).stdout.strip()
        mine = blob(h)
        if all(blob(p) != mine for p in parents):
            authors.add(lane(an))
    allowed = {INTEGRATOR}
    row = [lanes for p, lanes, *_ in owners if matches(p, path)]
    if row:   # the last matching row decides
        allowed |= {x.strip() for x in row[-1].split(",") if x.strip()}
    else:
        if path not in creators:
            first = git(repo, "log", "--diff-filter=A", "--format=%an", "--reverse", old, "--", path).splitlines()
            creators[path] = lane(first[0]) if first else None
        if creators[path]:
            allowed.add(creators[path])
    bad = sorted(authors - allowed)
    return [f"R1: {path}: changed by {', '.join(bad)}, not an owner ({', '.join(sorted(allowed))})"] if bad else []


def main():
    repo = "."   # a hook runs in the repository (GIT_DIR in the environment when set)
    args = sys.argv[1:]
    if "--repo" in args:
        k = args.index("--repo"); repo = args[k + 1]; del args[k:k + 2]
    t0 = time.perf_counter()
    if args and args[0] in ("preparing", "prepared", "committed", "aborted"):   # reference-transaction hook (git >= 2.46 adds preparing)
        if args[0] != "prepared":
            return 0
        todo = [l.split() for l in sys.stdin.read().splitlines() if l.strip()]
        todo = [(o, n) for o, n, r in todo if r == REF]
        # `git update-ref REF NEW` without an old value reports old as zeros: use the ref's current value
        cur = subprocess.run(["git", "-C", repo, "rev-parse", "-q", "--verify", REF], capture_output=True, text=True).stdout.strip()
        todo = [(cur if o == ZERO and cur else o, n) for o, n in todo]
    elif len(args) == 2:
        todo = [(git(repo, "rev-parse", args[0]).strip(), git(repo, "rev-parse", args[1]).strip())]
    else:
        print(__doc__.split("\n\n")[-1]); return 2
    bad = []
    for o, n in todo:
        try:
            bad += admit(repo, o, n)
        except Exception as e:            # fail closed
            bad.append(f"check crashed: {type(e).__name__}: {e}")
    dt = time.perf_counter() - t0
    for x in bad:
        print(f"isaw-admit: REFUSED {x}", file=sys.stderr)
    if todo:
        print(f"isaw-admit: {'ADMITTED' if not bad else 'REFUSED'} {len(bad)} {dt:.2f} s", file=sys.stderr)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
