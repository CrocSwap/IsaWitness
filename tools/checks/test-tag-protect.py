#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Self-contained plant tests for D2467 release-tag immutability in tools/checks/isaw-admit.py."""
import os
import shutil
import subprocess
import tempfile
import time
from pathlib import Path

ADMIT = Path(__file__).resolve().parent / "isaw-admit.py"


def run(cmd, cwd=None, check=True):
    r = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True)
    if check and r.returncode != 0:
        raise RuntimeError(f"cmd {cmd} failed (rc={r.returncode}):\n{r.stdout}\n{r.stderr}")
    return r


def main():
    tmp = Path(tempfile.mkdtemp(prefix="test-tag-protect-"))
    try:
        repo = tmp / "repo"
        hooks = tmp / "hooks"
        hooks.mkdir()
        hook = hooks / "reference-transaction"
        shutil.copy2(ADMIT, hook)
        os.chmod(hook, 0o755)

        run(["git", "init", "-b", "main", str(repo)])
        run(["git", "config", "user.name", "launch-1"], cwd=repo)
        run(["git", "config", "user.email", "launch-1@test"], cwd=repo)
        (repo / "a.txt").write_text("1\n", encoding="utf-8")
        run(["git", "add", "a.txt"], cwd=repo)
        run(["git", "commit", "-m", "c1"], cwd=repo)
        c1 = run(["git", "rev-parse", "HEAD"], cwd=repo).stdout.strip()
        (repo / "a.txt").write_text("2\n", encoding="utf-8")
        run(["git", "add", "a.txt"], cwd=repo)
        run(["git", "commit", "-m", "c2"], cwd=repo)
        c2 = run(["git", "rev-parse", "HEAD"], cwd=repo).stdout.strip()

        # Install hook
        run(["git", "config", "core.hooksPath", str(hooks)], cwd=repo)

        # Plant 1: creating a new v0.1 annotated tag succeeds
        t0 = time.perf_counter()
        run(["git", "tag", "-a", "v0.1", "-m", "release v0.1", c1], cwd=repo)
        dt_create = time.perf_counter() - t0
        assert run(["git", "rev-parse", "v0.1^{commit}"], cwd=repo).stdout.strip() == c1
        print(f"PASS plant 1: create v0.1 ok ({dt_create*1000:.1f} ms)")

        # Plant 2: moving existing v0.1 via git tag -f REFUSED
        r = run(["git", "tag", "-f", "-a", "v0.1", "-m", "move", c2], cwd=repo, check=False)
        assert r.returncode != 0 and "T0:" in r.stderr and "cannot be moved" in r.stderr, f"Plant 2: {r.stderr}"
        assert run(["git", "rev-parse", "v0.1^{commit}"], cwd=repo).stdout.strip() == c1
        print("PASS plant 2: move v0.1 via git tag -f refused")

        # Plant 3: moving existing v0.1 via git update-ref (old=ZERO) REFUSED
        r = run(["git", "update-ref", "refs/tags/v0.1", c2], cwd=repo, check=False)
        assert r.returncode != 0 and "T0:" in r.stderr and "cannot be moved" in r.stderr, f"Plant 3: {r.stderr}"
        assert run(["git", "rev-parse", "v0.1^{commit}"], cwd=repo).stdout.strip() == c1
        print("PASS plant 3: move v0.1 via update-ref refused")

        # Plant 4: deleting existing v0.1 via git tag -d REFUSED
        r = run(["git", "tag", "-d", "v0.1"], cwd=repo, check=False)
        assert r.returncode != 0 and "T0:" in r.stderr and "cannot be deleted" in r.stderr, f"Plant 4: {r.stderr}"
        assert run(["git", "rev-parse", "v0.1^{commit}"], cwd=repo).stdout.strip() == c1
        print("PASS plant 4: delete v0.1 refused")

        # Plant 5: non-v* tag (tmp-tag) can still be created, moved, and deleted
        run(["git", "tag", "tmp-tag", c1], cwd=repo)
        run(["git", "tag", "-f", "tmp-tag", c2], cwd=repo)
        run(["git", "tag", "-d", "tmp-tag"], cwd=repo)
        print("PASS plant 5: non-v* tag create/move/delete untouched")

        print("ALL 5/5 PLANTS PASSED")
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    main()
