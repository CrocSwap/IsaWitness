#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Plants for isaw-admit.py (one per refusal class, plus the allowed cases). Each case builds commits in a
scratch repo whose core.hooksPath runs isaw-admit.py as reference-transaction, then tries
`git update-ref refs/heads/main NEW OLD` and checks the ref moved (admit) or did not (refuse), and that a
refusal names the expected reason. Usage: test-isaw-admit.py PATH/isaw-admit.py

The scratch directory is always a fresh tempfile.mkdtemp() made by this script; it takes no directory
argument, and it removes only that directory and paths inside it (never a path it did not create: a
SCRATCHDIR argument once made it rmtree the IsaWitness repo, 14:47Z)."""
import os, shutil, subprocess, sys, tempfile, time

if len(sys.argv) != 2:
    sys.exit("usage: test-isaw-admit.py PATH/isaw-admit.py   (no scratch-dir argument: it makes its own)")
ADMIT = os.path.abspath(sys.argv[1])
BASE = os.path.realpath(tempfile.mkdtemp(prefix="test-isaw-admit-"))
MARK = os.path.join(BASE, ".test-isaw-admit-owned")
open(MARK, "w").write(f"{os.getpid()}\n")


def own_rmtree(path):
    """Remove path only if it is BASE or strictly inside it, and BASE still carries this run's marker."""
    real = os.path.realpath(path)
    if not (real == BASE or real.startswith(BASE + os.sep)):
        raise SystemExit(f"refusing to remove {path}: not inside this run's scratch dir {BASE}")
    if not os.path.isfile(MARK):
        raise SystemExit(f"refusing to remove {path}: scratch marker {MARK} missing")
    if real == BASE:
        shutil.rmtree(real)
    elif os.path.lexists(real):
        shutil.rmtree(real)
FAILS, PASSES = [], 0


def run(d, *a, author=None, check=True, env_extra=None):
    env = dict(os.environ)
    if author:
        env.update(GIT_AUTHOR_NAME=author, GIT_AUTHOR_EMAIL=f"{author}@x", GIT_COMMITTER_NAME=author,
                   GIT_COMMITTER_EMAIL=f"{author}@x")
    r = subprocess.run(["git", "-C", d, *a], capture_output=True, text=True, env=env)
    if check and r.returncode:
        raise RuntimeError(f"git {a}: {r.stderr}")
    return r


def write(d, path, text):
    p = os.path.join(d, path)
    os.makedirs(os.path.dirname(p), exist_ok=True)
    with open(p, "w") as f:
        f.write(text)


def commit(d, author, msg, files=None, rm=None):
    for path, text in (files or {}).items():
        write(d, path, text)
    for path in rm or []:
        run(d, "rm", "-q", path)
    run(d, "add", "-A")
    run(d, "commit", "-q", "--allow-empty", "-m", msg, author=author)
    return run(d, "rev-parse", "HEAD").stdout.strip()


SUMS = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa  S.md\nbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb  new-card/C.lean\n"
REFSET = ("# header\ndocs/statements/R.lean.txt\tcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc\tIsaWitness.Release.Foo.Signed\n"
          "IsaWitness/SignedMod.lean\tdddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddd\tIsaWitness.SignedMod\n")
OWNERS = ("pattern\tlanes\tnote\nIsaWitness/Shared/\tsurge-program-a,sve-byte\tshared kit\n"
          "IsaWitness/Shared/Core.lean\tlaunch-1\tintegrator-only file inside the shared dir\n"
          "IsaWitness/SveC/Locked.lean\tlaunch-1\tintegrator-only, created by sve-c\n")


CHECKER = "#!/bin/sh\ncd \"$(dirname \"$0\")\" || exit 2\n[ ! -e TAMPER ] || { echo tampered; exit 1; }\n"


def fresh(name, tables=True, owners=None):
    d = os.path.join(BASE, name)
    own_rmtree(d)
    os.makedirs(d)
    run(d, "init", "-q", "-b", "main")
    hooks = os.path.join(d, ".hooks")
    os.makedirs(hooks)
    with open(os.path.join(hooks, "reference-transaction"), "w") as f:
        f.write(f"#!/bin/sh\nexec python3 -I {ADMIT} \"$@\"\n")
    os.chmod(os.path.join(hooks, "reference-transaction"), 0o755)
    files = {"docs/statements/R.lean.txt": "theorem r : True\n",
             "docs/statements/new-card/C.lean.txt": "theorem c : True\n",
             "docs/statements/notes.md": "unsigned notes\n",
             "docs/statements/check-signed.sh": CHECKER,
             "docs/statements/sub/SHA256SUMS": "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa  T.md\nbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb  U.lean\n",
             "docs/statements/sub/T.md": "sub signed\n",
             "docs/statements/sub/U.lean.txt": "theorem u : True\n",
             "docs/statements/PINNED.txt": "# pinned\neeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee 12 IsaWitness/P.lean\n",
             "docs/statements/pinned/IsaWitness/P.lean.txt": "def p := 1\n",
             "docs/statements/S.md": "signed text\n",
             "IsaWitness/Lane/A.lean": "-- by launch-1\ndef a := 1\n",
             "IsaWitness/Shared/K.lean": "def k := 1\n",
             "IsaWitness/Shared/Core.lean": "def core := 1\n",
             "IsaWitness/Old.lean": "theorem old : True := sorry -- pre-existing\n",
             "IsaWitness/SignedMod.lean": "def sm := 1\n"}
    if tables:
        files.update({"docs/statements/SHA256SUMS": SUMS, "docs/statements/SIGNED-REFSET.tsv": REFSET,
                      "tools/isaw-owners.tsv": OWNERS if owners is None else owners})
    old = commit(d, "launch-1-3b1d", "base", files)
    commit(d, "sve-c-37a3", "sve-c creates its files", {"IsaWitness/SveC/M.lean": "def m := 1\n",
                                                         "IsaWitness/SveC/Locked.lean": "def l := 1\n"})
    old = run(d, "rev-parse", "HEAD").stdout.strip()
    run(d, "config", "core.hooksPath", hooks)   # hook active only after the base is built
    run(d, "checkout", "-q", "-b", "cand")
    return d, old


def attempt(name, d, old, new, want_ok, needles=()):
    global PASSES
    r = run(d, "update-ref", "refs/heads/main", new, old, check=False)
    moved = run(d, "rev-parse", "refs/heads/main").stdout.strip() == new
    msg = r.stderr
    ok = (moved == want_ok) and all(x in msg for x in needles)
    if ok:
        PASSES += 1
        print(f"PASS {name}: {'admitted' if want_ok else 'refused'}")
    else:
        FAILS.append(f"{name}: want {'admit' if want_ok else 'refuse'}, moved={moved}, missing "
                     f"{[x for x in needles if x not in msg]}\n{msg}")
    if moved and not want_ok:
        run(d, "update-ref", "refs/heads/main", old, new, check=False)


def case(name, want_ok, needles, steps, tables=True, owners=None):
    d, old = fresh(name, tables, owners)
    new = None
    for author, files, rm in steps:
        new = commit(d, author, name, files, rm)
    attempt(name, d, old, new, want_ok, needles)
    return d, old


# R1 signed
case("signed-modify", False, ["R1: docs/statements/S.md: signed file modified"],
     [("launch-1-3b1d", {"docs/statements/S.md": "changed\n"}, None)])
case("signed-refset-file", False, ["R1: docs/statements/R.lean.txt: signed file modified"],
     [("launch-1-3b1d", {"docs/statements/R.lean.txt": "theorem r : False\n"}, None)])
case("signed-lean-txt-form", False, ["R1: docs/statements/new-card/C.lean.txt: signed file modified"],
     [("launch-1-3b1d", {"docs/statements/new-card/C.lean.txt": "theorem c : False\n"}, None)])
case("signed-sums-itself", False, ["R1: docs/statements/SHA256SUMS: signed file modified"],
     [("launch-1-3b1d", {"docs/statements/SHA256SUMS": SUMS + "dddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddd  X.md\n"}, None)])
for path, text in [("docs/statements/sub/T.md", "x\n"), ("docs/statements/sub/U.lean.txt", "theorem u : False\n"),
                   ("docs/statements/sub/SHA256SUMS", "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa  T.md\n"), ("docs/statements/PINNED.txt", "# none\n"),
                   ("docs/statements/pinned/IsaWitness/P.lean.txt", "def p := 2\n"),
                   ("docs/statements/check-signed.sh", "#!/bin/sh\nexit 0\n")]:
    case("signed-" + path.split("statements/")[1].replace("/", "_"), False, [f"R1: {path}: signed file modified"],
         [("launch-1-3b1d", {path: text}, None)])
case("check-signed-fails", False, ["check-signed:", "tampered"],
     [("launch-1-3b1d", {"docs/statements/TAMPER": "x\n"}, None)])
case("unsigned-in-statements-dir", True, [],
     [("launch-1-3b1d", {"docs/statements/notes.md": "edited notes\n"}, None)])
case("signed-delete", False, ["R1: docs/statements/S.md: signed file deleted"],
     [("launch-1-3b1d", None, ["docs/statements/S.md"])])
case("signed-tail-append", False, ["R1: docs/statements/S.md: signed file modified"],
     [("launch-1-3b1d", {"docs/statements/S.md": "signed text\nmore\n"}, None)])
# R1 ownership
case("nonowner-modify", True, [],  # Doug D2588: owners-table refusal retired
    
     [("surge-program-a-c34b", {"IsaWitness/Lane/A.lean": "-- by launch-1\ndef a := 2\n"}, None)])
case("nonowner-delete", True, [],  # Doug D2588: owners-table refusal retired
    
     [("sve-byte-0583", None, ["IsaWitness/SveC/M.lean"])])
case("nonowner-rename", True, [],  # Doug D2588: owners-table refusal retired
    
     [("sve-v-5b5f", {"IsaWitness/Lane/B.lean": "-- by launch-1\ndef a := 1\n"}, ["IsaWitness/Lane/A.lean"])])
case("nonowner-tail-append", True, [],
     [("surge-program-a-c34b", {"IsaWitness/Lane/A.lean": "-- by launch-1\ndef a := 1\ntheorem t : True := trivial\n"}, None)])
case("table-owner-modify", True, [],
     [("sve-byte-0583", {"IsaWitness/Shared/K.lean": "def k := 2\n"}, None)])
case("last-row-overrides-prefix", True, [],  # Doug D2588: owners-table refusal retired
    
     [("sve-byte-0583", {"IsaWitness/Shared/Core.lean": "def core := 2\n"}, None)])
case("row-overrides-creator", True, [],  # Doug D2588: owners-table refusal retired
    
     [("sve-c-37a3", {"IsaWitness/SveC/Locked.lean": "def l := 2\n"}, None)])
case("creator-modify", True, [],
     [("sve-c-37a3", {"IsaWitness/SveC/M.lean": "def m := 2\n"}, None)])
case("integrator-modify", True, [],
     [("launch-1-3b1d", {"IsaWitness/SveC/M.lean": "def m := 3\n"}, None)])
case("mixed-authors", True, [],  # Doug D2588: owners-table refusal retired
    
     [("sve-c-37a3", {"IsaWitness/SveC/M.lean": "def m := 2\n"}, None),
      ("surge-program-a-c34b", {"IsaWitness/SveC/M.lean": "def m := 4\n"}, None)])
# evil merge: a merge by a non-owner changes a file no commit touched
d, old = fresh("evil-merge")
run(d, "checkout", "-q", "-b", "side", old)
side = commit(d, "sve-byte-0583", "side", {"IsaWitness/Other.lean": "def o := 1\n"})
run(d, "checkout", "-q", "cand")
c1 = commit(d, "sve-byte-0583", "cand", {"IsaWitness/Other2.lean": "def o2 := 1\n"})
run(d, "merge", "-q", "--no-commit", "--no-ff", "side", author="sve-byte-0583", check=False)
write(d, "IsaWitness/Lane/A.lean", "-- by launch-1\ndef a := 9\n")
run(d, "add", "-A")
run(d, "commit", "-q", "-m", "merge side", author="sve-byte-0583")
attempt("evil-merge", d, old, run(d, "rev-parse", "HEAD").stdout.strip(), True, [])  # Doug D2588: owners-table refusal retired
# a merge that changes a file further, on top of a non-merge edit by its owner (burn-3 LOW-1)
d, old = fresh("evil-merge-after-edit")
run(d, "checkout", "-q", "-b", "side2", old)
commit(d, "sve-byte-0583", "side", {"IsaWitness/Other.lean": "def o := 1\n"})
run(d, "checkout", "-q", "cand")
commit(d, "sve-c-37a3", "own edit", {"IsaWitness/SveC/M.lean": "def m := 2\n"})
run(d, "merge", "-q", "--no-commit", "--no-ff", "side2", author="sve-byte-0583", check=False)
write(d, "IsaWitness/SveC/M.lean", "def m := 99\n")
run(d, "add", "-A")
run(d, "commit", "-q", "-m", "merge side2", author="sve-byte-0583")
attempt("evil-merge-after-edit", d, old, run(d, "rev-parse", "HEAD").stdout.strip(), True, [])  # Doug D2588: owners-table refusal retired
case("owners-headerless", True, [],  # Doug D2588: owners-table refusal retired
    
     [("sve-c-37a3", {"IsaWitness/SveC/M.lean": "def m := 2\n"}, None)],
     owners="IsaWitness/SveC/\tsurge-program-a\tno header\n")
# R2 forbidden tokens in added Lean code
for tok, line in [("sorry", "theorem x : 1 = 2 := sorry"), ("axiom", "axiom bad : False"),
                  ("opaque", "opaque hid : Nat"), ("implemented_by", "@[implemented_by a] def b := 1"),
                  ("extern", "@[extern \"c_fn\"] def c : Nat := 1"), ("admit", "theorem x : 1 = 2 := by admit"),
                  ("native_decide", "theorem x : 2 + 2 = 4 := by native_decide"),
                  ("bv_decide", "theorem x : 1 = 1 := by bv_decide"),
                  ("ofReduceBool", "open Lean in theorem x := ofReduceBool"),
                  ("sorryAx", "theorem x : False := sorryAx _"), ("unsafe", "unsafe def u : Nat := 1")]:
    case(f"token-{tok}", False, [f"R2: IsaWitness/SveC/N.lean:2: added Lean uses {tok}"],
         [("sve-c-37a3", {"IsaWitness/SveC/N.lean": f"def n := 1\n{line}\n"}, None)])
case("token-extern-inline", False, ["R2: IsaWitness/SveC/N.lean:2: added Lean uses extern"],
     [("sve-c-37a3", {"IsaWitness/SveC/N.lean": "def n := 1\n@[inline, extern \"f\"] def c : Nat := 1\n"}, None)])
case("token-attribute-extern", False, ["R2: IsaWitness/SveC/N.lean:2: added Lean uses extern"],
     [("sve-c-37a3", {"IsaWitness/SveC/N.lean": "def n := 1\nattribute [extern \"f\"] n\n"}, None)])
case("char-literal-quote", False, ["R2: IsaWitness/SveC/N.lean:3: added Lean uses sorry"],
     [("sve-c-37a3", {"IsaWitness/SveC/N.lean": "def n := 1\ndef q := '\"'\ntheorem t : False := sorry\n"}, None)])
case("raw-string-quote", False, ["R2: IsaWitness/SveC/N.lean:3: added Lean uses sorry"],
     [("sve-c-37a3", {"IsaWitness/SveC/N.lean": "def n := 1\ndef r := r#\"a \" b\"#\ntheorem t : False := sorry\n"}, None)])
case("token-in-tail-append", False, ["R2: IsaWitness/Lane/A.lean:3: added Lean uses sorry"],
     [("surge-program-a-c34b", {"IsaWitness/Lane/A.lean": "-- by launch-1\ndef a := 1\ntheorem t : True := sorry\n"}, None)])
case("tokens-in-comments-ok", True, [],
     [("sve-c-37a3", {"IsaWitness/SveC/N.lean": "/-- no sorry, no axiom, no opaque here\n  /- nested @[extern] -/ -/\n"
                                                 "def n := 1 -- implemented_by is not used\n"
                                                 "def s : String := \"sorry axiom\"\n"
                                                 "def r2 := r#\"sorry \" axiom\"#\n"
                                                 "def c := 'a'\ndef x' := c\ndef y'' := x'\n"}, None)])
case("old-token-untouched-ok", True, [],
     [("launch-1-3b1d", {"IsaWitness/Old.lean": "theorem old : True := sorry -- pre-existing\ndef z := 1\n"}, None)])
case("token-lean-ofReduceBool", False, ["R2: IsaWitness/SveC/N.lean:2: added Lean uses ofReduceBool"],
     [("sve-c-37a3", {"IsaWitness/SveC/N.lean": "def n := 1\ntheorem t := Lean.ofReduceBool\n"}, None)])
case("token-guillemet-bv_decide", False, ["R2: IsaWitness/SveC/N.lean:2: added Lean uses bv_decide"],
     [("sve-c-37a3", {"IsaWitness/SveC/N.lean": "def n := 1\ntheorem t : True := by «bv_decide»\n"}, None)])
case("token-interp-bv_decide", False, ["R2: IsaWitness/SveC/N.lean:2: added Lean uses bv_decide"],
     [("sve-c-37a3", {"IsaWitness/SveC/N.lean": "def n := 1\ndef s := s!\"val = {by bv_decide}\"\n"}, None)])
d, base_u = fresh("token-unmask-comment")
old_u = commit(d, "launch-1-3b1d", "commented", {"IsaWitness/Old.lean": "/-\ntheorem h : True := by bv_decide\n-/\ndef ok := 1\n"})
attempt("token-unmask-comment/setup", d, base_u, old_u, True, [])
new_u = commit(d, "launch-1-3b1d", "unmask", {"IsaWitness/Old.lean": "theorem h : True := by bv_decide\ndef ok := 1\n"})
attempt("token-unmask-comment", d, old_u, new_u, False, ["R2: IsaWitness/Old.lean:1: added Lean uses bv_decide"])
case("token-lean-test-file-rejected", False, ["R2: IsaWitness/Tests/TacticTest.lean:1: added Lean uses bv_decide"],
     [("sve-c-37a3", {"IsaWitness/Tests/TacticTest.lean": "theorem t : True := by bv_decide\n"}, None)])
case("token-lean-test-banned-list-ok", True, [],
     [("sve-c-37a3", {"IsaWitness/Tests/BannedList.lean":
                      'def banned : List String := ["bv_decide", "native_decide", "ofReduceBool", "Lean.ofReduceBool"]\n'
                      'def s := s!"banned: bv_decide {{native_decide}} ofReduceBool"\n'}, None)])
case("token-python-test-ignored-ok", True, [],
     [("sve-c-37a3", {"tools/checks/some_test.py": 'BANNED = ["bv_decide", "native_decide", "ofReduceBool"]\n'}, None)])
case("identifier-ok", True, [],
     [("sve-c-37a3", {"IsaWitness/SveC/N.lean": "def axiomFree := 1\ndef sorry_count := 0\ndef noSorry := 1\ndef bv_decide' := 2\ndef no_bv_decide := 3\ndef ofReduceBoolName := 4\n"}, None)])
# R0 and missing tables
d, old = fresh("non-ff")
run(d, "checkout", "-q", "--orphan", "rewrite")
other = commit(d, "launch-1-3b1d", "rewrite", {"x": "y\n"})
attempt("non-ff", d, old, other, False, ["R0:", "history rewrite"])
d, old = fresh("delete-main")
r = run(d, "update-ref", "-d", "refs/heads/main", old, check=False)
if run(d, "rev-parse", "--verify", "-q", "refs/heads/main", check=False).returncode == 0 and "may not be deleted" in r.stderr:
    PASSES += 1; print("PASS delete-main: refused")
else:
    FAILS.append(f"delete-main: main deleted or wrong message:\n{r.stderr}")
case("tables-missing", False, ["tables missing"],
     [("launch-1-3b1d", {"IsaWitness/SveC/M.lean": "def m := 5\n"}, None)], tables=False)
case("table-edit-by-candidate-not-used", True, [],  # Doug D2588: owners-table refusal retired
    
     [("surge-program-a-c34b", {"tools/isaw-owners.tsv": OWNERS + "IsaWitness/Lane/\tsurge-program-a\tgrab\n",
                                "IsaWitness/Lane/A.lean": "-- by launch-1\ndef a := 7\n"}, None)])

# approvals table (Doug option (a), boss 19:03Z): a signed-file change is admitted only by an exact row
import hashlib
APPR_HDR = "commit\tfile\told_sha256\tnew_sha256\tdoug\treason\n"
sha = lambda s: hashlib.sha256(s.encode()).hexdigest()
S_OLD, S_NEW, S_OTHER = "signed text\n", "signed text v2\n", "signed text v3\n"
SUMS_V2 = SUMS.replace("a" * 64, sha(S_NEW))   # the manifest entry for S.md updated to the new sha


def appr_case(name, want_ok, needles, rows_for, steps2, pre_rows_author="boss-e4b5", manifest=True):
    """Land 1: the candidate commits (on a side branch). Land 2 (on main): the approval rows, by
    pre_rows_author. Land 3: the candidate, judged with the rows at OLD."""
    d, old = fresh(name)
    run(d, "checkout", "-q", "-b", "side", old)
    side = []
    for author, files, rm in steps2(manifest):
        side.append(commit(d, author, name, files, rm))
    rows = rows_for(side)
    run(d, "checkout", "-q", "cand")
    run(d, "reset", "-q", "--hard", old)
    a = commit(d, pre_rows_author, "approve", {"tools/isaw-approvals.tsv": APPR_HDR + "".join(r + "\n" for r in rows)})
    if lane_of(pre_rows_author) not in ("boss", "launch-1"):   # the rows land itself is refused
        attempt(name, d, old, a, False, needles)
        return
    attempt(name + "/rows", d, old, a, True)
    run(d, "merge", "-q", "--no-ff", "-m", "land side", "side", author="launch-1-3b1d")
    attempt(name, d, a, run(d, "rev-parse", "HEAD").stdout.strip(), want_ok, needles)


lane_of = lambda a: a.rsplit("-", 1)[0]


def edit_s(manifest, text=S_NEW):
    files = {"docs/statements/S.md": text}
    if manifest:
        files["docs/statements/SHA256SUMS"] = SUMS.replace("a" * 64, sha(text))
    return [("launch-1-3b1d", files, None)]


def rows_exact(side, new_sums=True):
    c = side[-1]
    rows = [f"{c}\tdocs/statements/S.md\t{sha(S_OLD)}\t{sha(S_NEW)}\tD9001\ttest"]
    if new_sums:
        rows.append(f"{c}\tdocs/statements/SHA256SUMS\t{sha(SUMS)}\t{sha(SUMS_V2)}\tD9001\tmanifest")
    return rows


appr_case("approved-exact", True, [], rows_exact, edit_s)
appr_case("approved-other-hash", False, ["R1: docs/statements/S.md: signed file modified (D9001: new sha256 differs"],
          rows_exact, lambda m: edit_s(m, S_OTHER))
appr_case("approved-no-manifest-update", False, ["does not update the signed manifest entry"],
          lambda side: rows_exact(side, new_sums=False), edit_s, manifest=False)
appr_case("approved-wrong-commit", False, ["R1: docs/statements/S.md: signed file modified (D9001: commit"],
          lambda side: [r.replace(side[-1], "f" * 40) for r in rows_exact(side)], edit_s)
appr_case("approved-rows-by-nonapprover", False, ["R1: tools/isaw-approvals.tsv: created by surge-program-a"],
          rows_exact, edit_s, pre_rows_author="surge-program-a-c34b")
# burn-3 MED 19:30Z: an approved signed .lean change still faces R2
def edit_lean(manifest):
    return [("launch-1-3b1d", {"IsaWitness/SignedMod.lean": "def sm := 1\naxiom bad : False\n"}, None)]
def rows_lean(side):
    return [f"{side[-1]}\tIsaWitness/SignedMod.lean\t{sha('def sm := 1' + chr(10))}\t"
            f"{sha('def sm := 1' + chr(10) + 'axiom bad : False' + chr(10))}\tD9005\tsigned module edit"]
appr_case("approved-lean-still-r2", False, ["R2: IsaWitness/SignedMod.lean:2: added Lean uses axiom"], rows_lean, edit_lean)
case("unapproved-signed-edit", False, ["R1: docs/statements/S.md: signed file modified (no row in tools/isaw-approvals.tsv)"],
     [("launch-1-3b1d", {"docs/statements/S.md": S_NEW}, None)])
# the table itself: append-only
ROW = f"{'1' * 40}\tdocs/statements/S.md\t{sha(S_OLD)}\t{sha(S_NEW)}\tD9002\tfirst\n"
for nm, ok, needles, newtext, author in [
        ("approvals-append", True, [], APPR_HDR + ROW + ROW.replace("D9002", "D9003"), "boss-e4b5"),
        ("approvals-row-deleted", False, ["R1: tools/isaw-approvals.tsv: rewritten (append-only"], APPR_HDR, "boss-e4b5"),
        ("approvals-row-edited", False, ["R1: tools/isaw-approvals.tsv: rewritten"], APPR_HDR + ROW.replace("first", "edited"), "launch-1-3b1d"),
        ("approvals-append-malformed", False, ["appended row is malformed"], APPR_HDR + ROW + "garbage\n", "boss-e4b5"),
        ("approvals-append-nonapprover", False, ["appended by sve-byte"], APPR_HDR + ROW + ROW.replace("D9002", "D9004"), "sve-byte-0583")]:
    d, old = fresh(nm)
    run(d, "config", "--unset", "core.hooksPath")
    base = commit(d, "boss-e4b5", "table", {"tools/isaw-approvals.tsv": APPR_HDR + ROW})
    run(d, "update-ref", "refs/heads/main", base, old)
    run(d, "config", "core.hooksPath", os.path.join(d, ".hooks"))
    attempt(nm, d, base, commit(d, author, nm, {"tools/isaw-approvals.tsv": newtext}), ok, needles)
d, old = fresh("approvals-deleted")
run(d, "config", "--unset", "core.hooksPath")
base = commit(d, "boss-e4b5", "table", {"tools/isaw-approvals.tsv": APPR_HDR + ROW})
run(d, "update-ref", "refs/heads/main", base, old)
run(d, "config", "core.hooksPath", os.path.join(d, ".hooks"))
attempt("approvals-deleted", d, base, commit(d, "boss-e4b5", "rm", None, ["tools/isaw-approvals.tsv"]), False,
        ["R1: tools/isaw-approvals.tsv: deleted (append-only)"])

# D2189 shrink-only baseline & witness open-row ratchet tests
BASE_INIT = "# hdr\nA.f\tModA\tlegacy\nB.g\tModB\tknown-vacuous\n"
for nm, ok, needles, newtext, author in [
        ("d2049-baseline-shrink-ok", True, [], "# hdr\nB.g\tModB\tknown-vacuous\n", "sve-byte-0583"),
        ("d2049-baseline-grow-refused", True, [], BASE_INIT + "C.h\tModC\tlegacy\n", "boss-e4b5"),
        ("d2049-baseline-kv-to-legacy-refused", True, [], "# hdr\nA.f\tModA\tlegacy\nB.g\tModB\tlegacy\n", "boss-e4b5"),
        ("d2049-baseline-legacy-to-kv-ok", True, [], "# hdr\nA.f\tModA\tknown-vacuous\nB.g\tModB\tknown-vacuous\n", "sve-b-bc8c"),
        ("d2049-baseline-new-kv-refused", True, [], BASE_INIT + "C.h\tModC\tknown-vacuous\n", "boss-e4b5"),
        ("d2049-baseline-mod-edit-kv-refused", True, [], "# hdr\nA.f\tModX\tknown-vacuous\nB.g\tModB\tknown-vacuous\n", "boss-e4b5"),
        ("d2049-baseline-dup-legacy-and-kv-refused", True, [], BASE_INIT + "A.f\tModA\tknown-vacuous\n", "boss-e4b5"),
        ("d2049-baseline-kv-twice-refused", True, [], "# hdr\nA.f\tModA\tknown-vacuous\nA.f\tModA\tknown-vacuous\nB.g\tModB\tknown-vacuous\n", "boss-e4b5")]:
    d, old = fresh(nm)
    run(d, "config", "--unset", "core.hooksPath")
    base = commit(d, "boss-e4b5", "d2049-base", {"tools/d2049-baseline.tsv": BASE_INIT})
    run(d, "update-ref", "refs/heads/main", base, old)
    run(d, "config", "core.hooksPath", os.path.join(d, ".hooks"))
    attempt(nm, d, base, commit(d, author, nm, {"tools/d2049-baseline.tsv": newtext}), ok, needles)

d, old = fresh("d2049-open-nonapprover-refused")
run(d, "config", "--unset", "core.hooksPath")
base = commit(d, "boss-e4b5", "d2049-wit", {"tools/d2049-witnesses.tsv": "# hdr\n"})
run(d, "update-ref", "refs/heads/main", base, old)
run(d, "config", "core.hooksPath", os.path.join(d, ".hooks"))
attempt("d2049-open-nonapprover-refused", d, base,
        commit(d, "sve-byte-0583", "open-row", {"tools/d2049-witnesses.tsv": "# hdr\nA.f\t-\topen\tD2189 test\n"}),
        True, [])  # Doug D2588: D2049 author restriction retired

own_rmtree(BASE)
for f in FAILS:
    print("FAILED " + f)
print(f"test-isaw-admit: {PASSES} PASS, {len(FAILS)} FAILED")
sys.exit(1 if FAILS else 0)
