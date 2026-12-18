#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Test of tools/tsvmerge.py through git, merged the way tools/checks/land.sh merges (a detached scratch worktree
at the old tip, `git merge -q --no-ff`, the repository's config). Exit 0 iff every case holds.
usage: python3 tools/tsvmerge_test.py"""
import os, shutil, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
REG = "tools/d2049-witnesses.tsv"
ENV = dict(os.environ, GIT_AUTHOR_NAME="t", GIT_AUTHOR_EMAIL="t@x", GIT_COMMITTER_NAME="t", GIT_COMMITTER_EMAIL="t@x")
fails = []


def g(d, *a):
    return subprocess.run(["git", "-C", d, *a], capture_output=True, text=True, env=ENV)


def row(k, w="W"):
    return f"IsaWitness.T.{k}\tIsaWitness.T.{w}\tjoint\tnote {k}\n"


def check(name, ok, detail=""):
    print(("PASS " if ok else "FAIL ") + name)
    if not ok:
        fails.append(f"{name}: {detail}")


def land_merge(repo, old, new):
    """land.sh's merge: scratch worktree detached at the old tip, merge --no-ff."""
    s = repo + ".scratch"
    g(repo, "worktree", "add", "-q", "--detach", s, old)
    r = g(s, "merge", "-q", "--no-ff", "--no-edit", "-m", "Land", new)
    text = open(os.path.join(s, REG), encoding="utf-8").read()
    g(s, "merge", "--abort"); g(repo, "worktree", "remove", "--force", s)
    return r, text


def main():
    t = tempfile.mkdtemp(prefix="tsvmerge-test-")
    try:
        repo = os.path.join(t, "repo"); os.makedirs(os.path.join(repo, "tools"))
        shutil.copy(os.path.join(HERE, "tsvmerge.py"), os.path.join(repo, "tools", "tsvmerge.py"))
        open(os.path.join(repo, ".gitattributes"), "w").write(REG + " merge=isaw-tsv\n")
        base = "# D2049 witness registry\n" + row("A") + row("B")
        open(os.path.join(repo, REG), "w").write(base)
        g(repo, "init", "-q", "-b", "main"); g(repo, "add", "-A"); g(repo, "commit", "-q", "-m", "base")

        def branch(name, extra, frm="main"):
            g(repo, "checkout", "-q", "-b", name, frm)
            open(os.path.join(repo, REG), "a").write(extra)
            g(repo, "commit", "-q", "-am", name)
            g(repo, "checkout", "-q", "main")
        branch("x", row("X1") + row("X2")); branch("y", row("Y1"))
        g(repo, "checkout", "-q", "-b", "tip", "y")   # main moved: y landed first (both appended at the end)
        # control: without the driver configured, git's text merge of the two appends conflicts (today's REJECTs)
        r, _ = land_merge(repo, "y", "x")
        check("control: no driver -> append/append conflict", r.returncode != 0 and "CONFLICT" in r.stdout + r.stderr,
              r.stdout + r.stderr)
        g(repo, "config", "merge.isaw-tsv.driver", f"{sys.executable} tools/tsvmerge.py %O %A %B")
        r, text = land_merge(repo, "y", "x")
        want = base + row("Y1") + row("X1") + row("X2")
        check("two branches appending rows merge clean (land.sh merge)", r.returncode == 0 and text == want,
              f"rc {r.returncode} {r.stdout}{r.stderr}\n{text}")
        branch("z", row("Y1", "OTHER"))   # z adds key Y1 with a different witness: a duplicate key after the merge
        r, text = land_merge(repo, "y", "z")
        check("a duplicate key (same claim, other witness) still conflicts",
              r.returncode != 0 and "tsvmerge: CONFLICT key IsaWitness.T.Y1" in r.stdout + r.stderr and "<<<<<<<" in text,
              f"rc {r.returncode} {r.stdout}{r.stderr}\n{text}")
        branch("same", row("Y1"))           # both sides added the identical row: kept once
        r, text = land_merge(repo, "y", "same")
        check("an identical row added on both sides is kept once", r.returncode == 0 and text.count(row("Y1")) == 1,
              f"rc {r.returncode}\n{text}")
        # refusal (reviewer-2 MED-1): ours holds a duplicate key and theirs appends 3 rows; the driver must leave
        # git's text merge with markers, theirs' rows inside them, never ours unchanged
        g(repo, "checkout", "-q", "-b", "dupours", "main")
        open(os.path.join(repo, REG), "a").write(row("D") + row("D", "W2"))
        g(repo, "commit", "-q", "-am", "dupours"); g(repo, "checkout", "-q", "main")
        branch("three", row("T1") + row("T2") + row("T3"))
        r, text = land_merge(repo, "dupours", "three")
        inside = text.split("<<<<<<<", 1)[-1].split(">>>>>>>", 1)[0] if "<<<<<<<" in text else ""
        check("a refusal leaves git's text merge with markers, theirs' rows inside",
              r.returncode != 0 and "tsvmerge: refused" in r.stdout + r.stderr
              and all(row(k) in inside for k in ("T1", "T2", "T3")),
              f"rc {r.returncode} {r.stdout}{r.stderr}\n{text}")
        # a repeated comment line refuses too (reviewer-2 LOW-1: the merge must not collapse lines neither side changed)
        g(repo, "checkout", "-q", "-b", "sep", "main")
        open(os.path.join(repo, REG), "a").write("# ---\n" + row("S1") + "# ---\n")
        g(repo, "commit", "-q", "-am", "sep"); g(repo, "checkout", "-q", "main")
        r, text = land_merge(repo, "sep", "three")
        check("a repeated comment line refuses into the text merge, both separators kept",
              r.returncode != 0 and "duplicate comment line" in r.stdout + r.stderr and text.count("# ---\n") >= 2,
              f"rc {r.returncode} {r.stdout}{r.stderr}\n{text}")
    finally:
        shutil.rmtree(t, ignore_errors=True)
    print("tsvmerge_test: " + ("OK" if not fails else f"{len(fails)} failures"))
    for f in fails:
        print("FAILED " + f)
    return 0 if not fails else 1


if __name__ == "__main__":
    sys.exit(main())
