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
  tools/isaw-owners.tsv  (Doug D2588: no longer read; ownership is enforced for signed files only)
                         pattern<TAB>lanes<TAB>note
                         pattern: a path, a directory prefix ending in `/`, or an fnmatch glob;
                         lanes: comma list of agent roles (author name without the -xxxx suffix).
                         The LAST matching row decides (later, more specific rows override earlier
                         prefixes); a path no row matches falls back to its creator lane.
SHA256SUMS and SIGNED-REFSET.tsv must exist at OLD; otherwise every update is refused.

  tools/isaw-approvals.tsv  (Doug option (a), boss 19:03Z) commit<TAB>file<TAB>old_sha256<TAB>new_sha256<TAB>doug<TAB>reason
                         one row per signed file a commit may change: the exact commit (40 hex), the signed
                         path, the file's sha256 before and after (new `-` = deleted), the Doug D-number that
                         approved it (D<digits>), and a reason. Boss appends a row only after Doug's explicit
                         yes. Rows are read at OLD, so an approval lands before the change it approves.

Rules on OLD..NEW:
  R0  NEW is a descendant of OLD (no history rewrite), and main is not deleted.
  R1  every file that exists at OLD and is modified, retyped or deleted (renames count as deletions):
      - a signed file: refused, unless APPROVED: a row of OLD's approvals table names it with a commit C
        in OLD..NEW such that the file's sha256 is old_sha256 at OLD and at C's first parent and is
        new_sha256 at C and at NEW (deleted at both, for `-`); and the same land updates the manifests:
        every signed manifest naming the file (a SHA256SUMS, PINNED.txt for pinned/, the REFSET row)
        names it with new_sha256 at NEW (or no longer names it, for `-`). check-signed still runs;
      - tools/isaw-approvals.tsv: append-only. Modified only by a pure tail append whose new rows are
        well formed, by commits of boss or the integrator only; deleted, retyped or rewritten: refused;
      - any other file: allowed, whoever changed it (Doug D2588: the owners-table refusal is retired).
  (Doug D2588: the D2049 baseline/witness-table rules are retired with C17.)
  R2  no line added/changed or unmasked in a .lean file (comments, string, raw-string and char literals
      excluded; `{...}` in interpolated strings scanned) contains the word sorry, sorryAx, admit, axiom,
      opaque, implemented_by, extern, native_decide, bv_decide, ofReduceBool or unsafe (Doug D2957, D2958).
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
import collections, fnmatch, os, re, subprocess, sys, time

ZERO = "0" * 40
REF = "refs/heads/main"
TAG_PREFIX = "refs/tags/v"   # D2467: versioned release tags are immutable once created
RELEASE_STAGING_TSV = "/home/doug/fleet/rw/land-store/releases-staging.tsv"  # D-OVERNIGHT-1218 T1
RELEASE_QUAL_DIR = "/home/doug/fleet/rw/relqual"                             # D-OVERNIGHT-1218 T1
INTEGRATOR = "launch-1"
SUMS_T, REFSET_T, OWNERS_T = "docs/statements/SHA256SUMS", "docs/statements/SIGNED-REFSET.tsv", "tools/isaw-owners.tsv"
APPROVALS_T = "tools/isaw-approvals.tsv"
D2049_BASE_T = "tools/d2049-baseline.tsv"
D2049_WIT_T = "tools/d2049-witnesses.tsv"
D2049_ALLOW_T = "tools/d2049-allowlist.txt"
RULING_RE = re.compile(r"\bD[0-9]+\b")
APPROVALS_HDR = "commit\tfile\told_sha256\tnew_sha256\tdoug\treason"
APPROVERS = {"boss", "launch-1"}   # lanes whose commits may append approval rows
TOKEN_RE = re.compile(r"(?<![\w'])(sorry|sorryAx|admit|axiom|opaque|implemented_by|extern|native_decide|bv_decide|ofReduceBool|unsafe)(?![\w'!?])")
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


def blob_sha(repo, rev, path):
    """sha256 of path's bytes at rev, or None when path does not exist there."""
    import hashlib
    r = subprocess.run(["git", "-C", repo, "cat-file", "blob", f"{rev}:{path}"], capture_output=True)
    return hashlib.sha256(r.stdout).hexdigest() if r.returncode == 0 else None


def manifest_names(repo, rev):
    """{signed path: sha256} as the manifests at rev name them: every SHA256SUMS outside pinned/ (a named
    X.lean is the committed X.lean.txt), PINNED.txt's pinned/<path>.txt, and SIGNED-REFSET.tsv's rows."""
    out = {}
    for man in git(repo, "ls-tree", "-r", "--name-only", rev, "--", STMT).splitlines():
        if man.endswith("/SHA256SUMS") and not man.startswith(STMT + "pinned/"):
            d = man[: -len("SHA256SUMS")]
            for ln in git(repo, "show", f"{rev}:{man}").splitlines():
                parts = ln.split(None, 1)
                if len(parts) == 2 and re.fullmatch(r"[0-9a-f]{64}", parts[0]):
                    name = d + parts[1].strip().lstrip("*")
                    out[name + ".txt" if name.endswith(".lean") else name] = parts[0]
    for path, col in ((PINNED, None), (REFSET_T, None)):
        try:
            txt = git(repo, "show", f"{rev}:{path}")
        except RuntimeError:
            continue
        for ln in txt.splitlines():
            if not ln.strip() or ln.startswith("#"):
                continue
            if path == PINNED:
                parts = ln.split()
                if len(parts) >= 3 and re.fullmatch(r"[0-9a-f]{64}", parts[0]):
                    out[f"{STMT}pinned/{parts[2]}.txt"] = parts[0]
            else:
                c = ln.split("\t")
                if len(c) >= 2 and re.fullmatch(r"[0-9a-f]{64}", c[1].strip()):
                    out[c[0].strip()] = c[1].strip()
    return out


APPROVAL_ROW = re.compile(r"[0-9a-f]{40}\t[^\t]+\t[0-9a-f]{64}\t([0-9a-f]{64}|-)\tD\d+\t\S.*")


def read_approvals(repo, rev):
    """Rows of the approvals table at rev ([] when absent). A malformed table approves nothing."""
    try:
        txt = git(repo, "show", f"{rev}:{APPROVALS_T}")
    except RuntimeError:
        return []
    lines = txt.splitlines()
    if not lines or lines[0] != APPROVALS_HDR:
        raise ValueError(f"{APPROVALS_T}: first line must be the header {APPROVALS_HDR!r}")
    rows = []
    for ln in lines[1:]:
        if not ln.strip():
            continue
        if not APPROVAL_ROW.fullmatch(ln):
            raise ValueError(f"{APPROVALS_T}: bad row {ln!r}")
        rows.append(ln.split("\t"))
    return rows


def approved(repo, old, new, path, rows, names_old, names_new):
    """'' when a row of the approvals table admits OLD..NEW's change of the signed path, else the reason."""
    cand = [r for r in rows if r[1] == path]
    if not cand:
        return "no row in " + APPROVALS_T
    s_old, s_new = blob_sha(repo, old, path), blob_sha(repo, new, path)
    why = []
    for c, _, o_sha, n_sha, dnum, _ in cand:
        n_want = None if n_sha == "-" else n_sha
        inside = subprocess.run(["git", "-C", repo, "merge-base", "--is-ancestor", c, new]).returncode == 0 and \
            subprocess.run(["git", "-C", repo, "merge-base", "--is-ancestor", c, old]).returncode != 0
        if not inside:
            why.append(f"{dnum}: commit {c[:11]} is not in {old[:11]}..{new[:11]}"); continue
        parent = subprocess.run(["git", "-C", repo, "rev-parse", "-q", "--verify", f"{c}^1"],
                                capture_output=True, text=True).stdout.strip()
        if s_old != o_sha or (parent and blob_sha(repo, parent, path) != o_sha):
            why.append(f"{dnum}: old sha256 differs"); continue
        if s_new != n_want or blob_sha(repo, c, path) != n_want:
            why.append(f"{dnum}: new sha256 differs (the change is not exactly {c[:11]}'s approved content)"); continue
        if path in names_old and names_new.get(path) != n_want:
            why.append(f"{dnum}: the same land does not update the signed manifest entry for it to the new sha256"); continue
        return ""
    return "; ".join(why)


def approvals_edit(repo, old, new, st):
    """R1 for the approvals table itself: append-only, well-formed rows, by boss or the integrator."""
    if st[0] != "M":
        return [f"R1: {APPROVALS_T}: {'deleted' if st[0] == 'D' else 'retyped'} (append-only)"]
    ob = git(repo, "cat-file", "blob", f"{old}:{APPROVALS_T}", text=False)
    nb = git(repo, "cat-file", "blob", f"{new}:{APPROVALS_T}", text=False)
    v = []
    if not nb.startswith(ob) or (ob and not ob.endswith(b"\n")):
        v.append(f"R1: {APPROVALS_T}: rewritten (append-only: rows may only be added at the end)")
    else:
        for ln in nb[len(ob):].decode("utf-8", "replace").splitlines():
            if ln.strip() and not APPROVAL_ROW.fullmatch(ln):
                v.append(f"R1: {APPROVALS_T}: appended row is malformed: {ln[:120]!r}")
    authors = {lane(a) for a in git(repo, "log", "--format=%an", f"{old}..{new}", "--", APPROVALS_T).splitlines() if a}
    if authors - APPROVERS:
        v.append(f"R1: {APPROVALS_T}: appended by {', '.join(sorted(authors - APPROVERS))} (only {', '.join(sorted(APPROVERS))})")
    return v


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


_HUNK_RE = re.compile(r"^@@ -(\d+)(?:,(\d+))? \+(\d+)(?:,(\d+))? @@", re.M)


def lean_code_tokens(src):
    """Map 1-based line number -> list of forbidden tokens in live Lean code (comments, docstrings,
    char literals, raw strings and string literals excluded; `{...}` in interpolated strings scanned)."""
    hits, i, n, line, depth = {}, 0, len(src), 1, 0
    buf = []
    interp_braces = []
    in_str = False
    str_interp = False

    def flush(ln):
        if buf:
            toks = [m.group(1) for m in TOKEN_RE.finditer("".join(buf))]
            if toks:
                hits.setdefault(ln, []).extend(toks)
            buf.clear()

    while i < n:
        c = src[i]
        if in_str:
            if c == "\\" and i + 1 < n:
                if src[i + 1] == "\n":
                    flush(line); line += 1
                i += 2; continue
            if str_interp and c == "{":
                if i + 1 < n and src[i + 1] == "{":
                    i += 2; continue
                interp_braces.append(0)
                in_str = False
                buf.append(" ")
                i += 1; continue
            if c == '"':
                in_str = False
                str_interp = False
                buf.append(" ")
                i += 1; continue
            if c == "\n":
                flush(line); line += 1
            i += 1; continue
        if depth:
            if src.startswith("/-", i):
                depth += 1; i += 2; continue
            if src.startswith("-/", i):
                depth -= 1; i += 2; continue
            if c == "\n":
                flush(line); line += 1
            i += 1; continue
        if src.startswith("/-", i):
            depth = 1; buf.append(" "); i += 2; continue
        if src.startswith("--", i):
            j = src.find("\n", i)
            if j < 0:
                break
            flush(line); line += 1; i = j + 1; continue
        if c == "'" and not (i and IDENT_CH.match(src[i - 1])):
            m = CHAR_RE.match(src, i)
            if m:
                buf.append(" "); i = m.end(); continue
        if c == "r" and not (i and IDENT_CH.match(src[i - 1])):
            m = re.match(r'r(#*)"', src[i:i + 40])
            if m:
                close = '"' + m[1]
                j = src.find(close, i + m.end())
                end = n if j < 0 else j + len(close)
                nl = src.count("\n", i, end)
                if nl:
                    flush(line); line += nl
                else:
                    buf.append(" ")
                i = end; continue
        if c == '"':
            in_str = True
            str_interp = (i > 0 and src[i - 1] == "!")
            buf.append(" ")
            i += 1; continue
        if interp_braces:
            if c == "{":
                interp_braces[-1] += 1
                buf.append(c); i += 1; continue
            if c == "}":
                if interp_braces[-1] > 0:
                    interp_braces[-1] -= 1
                    buf.append(c); i += 1; continue
                interp_braces.pop()
                in_str = True
                str_interp = True
                buf.append(" "); i += 1; continue
        if c == "\n":
            flush(line); line += 1; i += 1; continue
        buf.append(c); i += 1
    flush(line)
    return hits


def lean_code_lines(src):
    return set(lean_code_tokens(src))


def _diff_hunks(repo, old, new, path):
    diff = git(repo, "diff", "-U0", "--no-color", "--no-ext-diff", old, new, "--", path)
    out = []
    for m in _HUNK_RE.finditer(diff):
        old_s = int(m[1])
        old_c = 1 if m[2] is None else int(m[2])
        new_s = int(m[3])
        new_c = 1 if m[4] is None else int(m[4])
        out.append((old_s, old_c, new_s, new_c))
    return out


def _diff_old_line(hunks, new_ln):
    old_cur, new_cur = 1, 1
    for old_s, old_c, new_s, new_c in hunks:
        if new_c == 0:
            if new_ln <= new_s:
                return old_cur + (new_ln - new_cur)
            new_cur = new_s + 1
            old_cur = old_s + old_c
        else:
            if new_ln < new_s:
                return old_cur + (new_ln - new_cur)
            if new_ln < new_s + new_c:
                return None
            new_cur = new_s + new_c
            old_cur = (old_s + 1) if old_c == 0 else (old_s + old_c)
    return old_cur + (new_ln - new_cur)


def admit(repo, old, new):
    v = []
    if new == ZERO:
        return ["R0: refs/heads/main may not be deleted"]
    if old == ZERO:
        return ["R0: refs/heads/main may not be created by a land"]
    if subprocess.run(["git", "-C", repo, "merge-base", "--is-ancestor", old, new]).returncode != 0:
        return [f"R0: {new[:11]} does not descend from {old[:11]} (history rewrite)"]
    signed = signed_set(repo, old)
    if signed is None:
        return [f"tables missing at {old[:11]}: {SUMS_T} and {REFSET_T} must exist (land them first)"]
    v += check_signed(repo, old, new)
    changes = git(repo, "diff", "--name-status", "--no-renames", "-z", old, new).split("\0")
    pairs = list(zip(changes[0::2], changes[1::2]))
    creators = {}
    try:
        rows = read_approvals(repo, old)
    except ValueError as e:
        rows = []
        v.append(f"R1: {e} (at {old[:11]}: no change of a signed file is approved)")
    names = None
    for st, path in pairs:
        # Doug D2588: the D2049 baseline shrink-only ratchet and witness-table row rules belonged to C17 (witness
        # registration), which is no longer a land check; these tables are ordinary files now.
        if path == APPROVALS_T:
            if st[0] in "MDT":
                v += approvals_edit(repo, old, new, st)
            else:   # created: header and rows checked as an append to an empty table
                nb = git(repo, "cat-file", "blob", f"{new}:{path}", text=False).decode("utf-8", "replace").splitlines()
                if not nb or nb[0] != APPROVALS_HDR:
                    v.append(f"R1: {APPROVALS_T}: created without the header {APPROVALS_HDR!r}")
                v += [f"R1: {APPROVALS_T}: row is malformed: {ln[:120]!r}" for ln in nb[1:] if ln.strip() and not APPROVAL_ROW.fullmatch(ln)]
                authors = {lane(a) for a in git(repo, "log", "--format=%an", f"{old}..{new}", "--", path).splitlines() if a}
                if authors - APPROVERS:
                    v.append(f"R1: {APPROVALS_T}: created by {', '.join(sorted(authors - APPROVERS))} (only {', '.join(sorted(APPROVERS))})")
            continue
        if st[0] in "MDT":
            if path in signed:
                if names is None:
                    names = (manifest_names(repo, old), manifest_names(repo, new))
                why = approved(repo, old, new, path, rows, *names)
                if why:
                    v.append(f"R1: {path}: signed file {'deleted' if st[0] == 'D' else 'modified'} ({why})")
                # no owner check for a signed file (the approval decides), but an added .lean line still
                # faces R2 below: Doug approves a sha, not a token-free text (burn-3 MED 19:30Z)
            # Doug D2588: any other file may be changed by anyone (no owners-table refusal; D783 "make the change
            # yourself"). owner_check is no longer called.
        if st[0] in "AMT" and path.endswith(".lean"):
            src = git(repo, "cat-file", "blob", f"{new}:{path}", text=False).decode("utf-8", "replace")
            new_hits = lean_code_tokens(src)
            if not new_hits:
                continue
            bad_entries = []
            if st[0] == "A":
                for ln, toks in sorted(new_hits.items()):
                    bad_entries.append((ln, toks[0]))
            else:
                old_r = subprocess.run(["git", "-C", repo, "cat-file", "blob", f"{old}:{path}"],
                                       capture_output=True)
                old_hits = lean_code_tokens(old_r.stdout.decode("utf-8", "replace")) if old_r.returncode == 0 else {}
                hunks = _diff_hunks(repo, old, new, path) if old_r.returncode == 0 else None
                for ln, toks in sorted(new_hits.items()):
                    old_ln = None if hunks is None else _diff_old_line(hunks, ln)
                    if old_ln is None:
                        bad_entries.append((ln, toks[0]))
                    else:
                        old_cnt = collections.Counter(old_hits.get(old_ln, ()))
                        for tok in toks:
                            if old_cnt[tok] > 0:
                                old_cnt[tok] -= 1
                            else:
                                bad_entries.append((ln, tok))
                                break
            for ln, tok in bad_entries[:5]:
                v.append(f"R2: {path}:{ln}: added Lean uses {tok}")
            if len(bad_entries) > 5:
                v.append(f"R2: {path}: {len(bad_entries) - 5} more added lines with forbidden tokens")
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


def _check_tag_creation(repo, r, n):
    """D-OVERNIGHT-1218 T1 (provisional): guard refs/tags/v* CREATION:
    (1) annotated tag object (cat-file -t == tag),
    (2) peeled commit rev is in RELEASE_STAGING_TSV,
    (3) RELEASE_QUAL_DIR/<rev11>/{osw,phasec}.verdict both say '<rev> PASS ...'."""
    bad = []
    obj_t = subprocess.run(["git", "-C", repo, "cat-file", "-t", n],
                           capture_output=True, text=True).stdout.strip()
    if obj_t != "tag":
        bad.append(f"T1: {r}: release tag must be annotated (got {obj_t or 'unknown'}, D-OVERNIGHT-1218)")
        return bad
    rev = subprocess.run(["git", "-C", repo, "rev-parse", "-q", "--verify", f"{n}^{{commit}}"],
                         capture_output=True, text=True).stdout.strip()
    if len(rev) != 40:
        bad.append(f"T1: {r}: tag {n[:11]} does not peel to a commit")
        return bad
    # (2) releases-staging.tsv contains rev
    staged = False
    if os.path.isfile(RELEASE_STAGING_TSV):
        with open(RELEASE_STAGING_TSV, encoding="utf-8") as f:
            lines = [ln for ln in f.read().splitlines() if ln.strip()]
        if len(lines) >= 2:
            head = lines[0].split("\t")
            if "rev" in head:
                ri = head.index("rev")
                for ln in lines[1:]:
                    cols = ln.split("\t")
                    if ri < len(cols) and cols[ri] == rev:
                        staged = True
                        break
    if not staged:
        bad.append(f"T1: {r}: rev {rev[:11]} not staged in {RELEASE_STAGING_TSV}")
    # (3) relqual/<rev11>/{osw,phasec}.verdict both say '<rev> PASS ...'
    qdir = os.path.join(RELEASE_QUAL_DIR, rev[:11])
    for cons in ("osw", "phasec"):
        vp = os.path.join(qdir, f"{cons}.verdict")
        if not os.path.isfile(vp):
            bad.append(f"T1: {r}: missing qualification verdict {vp}")
            continue
        with open(vp, encoding="utf-8") as f:
            vlines = [ln.strip() for ln in f.read().splitlines() if ln.strip()]
        if len(vlines) != 1:
            bad.append(f"T1: {r}: {vp} must have exactly 1 verdict line (got {len(vlines)})")
            continue
        parts = vlines[0].split()
        if len(parts) < 2 or parts[0] != rev or parts[1] != "PASS":
            bad.append(f"T1: {r}: {vp} not PASS for {rev[:11]} (got {vlines[0][:80]!r})")
    return bad


def check_tag_updates(repo, raw):
    """D2467 (T0) + D-OVERNIGHT-1218 (T1): refs/tags/v* are immutable once created, and new v* tags require
    an annotated tag object + staged store + OSW & phasec PASS verdicts."""
    bad = []
    for o, n, r in raw:
        if not r.startswith(TAG_PREFIX):
            continue
        cur = subprocess.run(["git", "-C", repo, "rev-parse", "-q", "--verify", r],
                             capture_output=True, text=True).stdout.strip()
        eff_old = cur if (o == ZERO and cur) else o
        if eff_old == ZERO:
            if n != ZERO:
                bad.extend(_check_tag_creation(repo, r, n))
            continue
        if n == ZERO:
            bad.append(f"T0: {r}: release tags are immutable and cannot be deleted (D2467)")
        elif n != eff_old:
            bad.append(f"T0: {r}: release tags are immutable and cannot be moved ({eff_old[:11]} -> {n[:11]}, D2467)")
    return bad


def main():
    repo = "."   # a hook runs in the repository (GIT_DIR in the environment when set)
    args = sys.argv[1:]
    if "--repo" in args:
        k = args.index("--repo"); repo = args[k + 1]; del args[k:k + 2]
    t0 = time.perf_counter()
    tag_bad = []
    if args and args[0] in ("preparing", "prepared", "committed", "aborted"):   # reference-transaction hook (git >= 2.46 adds preparing)
        if args[0] != "prepared":
            return 0
        raw = [l.split() for l in sys.stdin.read().splitlines() if l.strip()]
        try:
            tag_bad = check_tag_updates(repo, raw)
        except Exception as e:            # fail closed
            tag_bad = [f"T0: tag check crashed: {type(e).__name__}: {e}"]
        todo = [(o, n) for o, n, r in raw if r == REF]
        # `git update-ref REF NEW` without an old value reports old as zeros: use the ref's current value
        cur = subprocess.run(["git", "-C", repo, "rev-parse", "-q", "--verify", REF], capture_output=True, text=True).stdout.strip()
        todo = [(cur if o == ZERO and cur else o, n) for o, n in todo]
    elif len(args) == 2:
        todo = [(git(repo, "rev-parse", args[0]).strip(), git(repo, "rev-parse", args[1]).strip())]
    else:
        print(__doc__.split("\n\n")[-1]); return 2
    bad = list(tag_bad)
    for o, n in todo:
        try:
            bad += admit(repo, o, n)
        except Exception as e:            # fail closed
            bad.append(f"check crashed: {type(e).__name__}: {e}")
    dt = time.perf_counter() - t0
    for x in bad:
        print(f"isaw-admit: REFUSED {x}", file=sys.stderr)
    if todo or tag_bad:
        print(f"isaw-admit: {'ADMITTED' if not bad else 'REFUSED'} {len(bad)} {dt:.2f} s", file=sys.stderr)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
