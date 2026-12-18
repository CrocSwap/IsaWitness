#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Self-contained plant tests for D2467 P2 release_changelog.py + env_diff.lean (incl. M3 + L3)."""
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

CHANGELOG = Path(__file__).resolve().parent / "release_changelog.py"


def run(cmd, cwd=None, check=True):
    r = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True)
    if check and r.returncode != 0:
        raise RuntimeError(f"cmd {cmd} failed (rc={r.returncode}):\n{r.stdout}\n{r.stderr}")
    return r


def main():
    tmp = Path(tempfile.mkdtemp(prefix="test-changelog-"))
    try:
        old_s = tmp / "old"
        new_s = tmp / "new"
        for d in (old_s, new_s):
            (d / "Pkg").mkdir(parents=True)

        (old_s / "Pkg" / "ExportMod.lean").write_text(
            "def keptUnchanged (n : Nat) : Nat := n + 10\n"
            "def removedDecl (n : Nat) : Nat := n\n"
            "def typeChanged (n : Nat) : Nat := n\n"
            "def bodyOnlyChanged (n : Nat) : Nat := n + 1\n"
            "theorem keptThm (n : Nat) : n = n := rfl\n"
            "theorem axiomAddedThm : True := trivial\n",
            encoding="utf-8",
        )
        (new_s / "Pkg" / "ExportMod.lean").write_text(
            "private axiom evilAx : True\n"
            "def keptUnchanged (n : Nat) : Nat := n + 10\n"
            "def addedDecl (n : Nat) : Nat := n * 2\n"
            "def typeChanged (n : Nat) : Bool := n == 0\n"
            "def bodyOnlyChanged (n : Nat) : Nat := n + 2\n"
            "theorem keptThm (n : Nat) : n = n := rfl\n"
            "theorem axiomAddedThm : True := evilAx\n",
            encoding="utf-8",
        )

        run(["lean", "-o", str(old_s / "Pkg" / "ExportMod.olean"), str(old_s / "Pkg" / "ExportMod.lean")], cwd=old_s)
        run(["lean", "-o", str(new_s / "Pkg" / "ExportMod.olean"), str(new_s / "Pkg" / "ExportMod.lean")], cwd=new_s)

        out_md = tmp / "RELEASE-v0.2.md"
        r = run([
            sys.executable, str(CHANGELOG),
            "--old-store", str(old_s), "--new-store", str(new_s),
            "--old-tag", "v0.1", "--new-tag", "v0.2",
            "--old-rev", "11111111111", "--new-rev", "22222222222",
            "--modules", "Pkg.ExportMod",
            "--out", str(out_md),
        ])
        print(r.stdout.strip())
        md = out_md.read_text(encoding="utf-8")

        assert "Public declarations added: **1**" in md, md
        assert "Public declarations removed: **1**" in md, md
        assert "Statement / type changes: **1**" in md, md
        assert "Definition-body-only changes (reduction risk): **1**" in md, md
        assert "Axiom-set changes on exported claims (trust): **1**" in md, md
        assert "(+1 new)" in md and "evilAx` (NEW)" in md, md
        assert "`addedDecl`" in md and "`removedDecl`" in md
        assert "`typeChanged`" in md and "`bodyOnlyChanged`" in md
        assert "`axiomAddedThm`" in md and "evilAx" in md
        assert "keptUnchanged" not in md and "keptThm" not in md
        print("ALL 5/5 PLANTS PASSED (added, removed, type_changed, body_only_changed, M3 private axiom)")
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    main()
