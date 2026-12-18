#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Self-contained plant tests for D2467 T0 (immutability) + D-OVERNIGHT-1218 T1 (creation guard)
in tools/checks/isaw-admit.py (10 plants, incl. reviewer-2 L1 packed-refs & update-ref -d)."""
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
        staging = tmp / "releases-staging.tsv"
        qual = tmp / "relqual"
        qual.mkdir()

        # Patch constants in temp hook copy (no env overrides in production hook)
        src = ADMIT.read_text(encoding="utf-8")
        src = src.replace("/home/doug/fleet/rw/land-store/releases-staging.tsv", str(staging))
        src = src.replace("/home/doug/fleet/rw/relqual", str(qual))
        hook = hooks / "reference-transaction"
        hook.write_text(src, encoding="utf-8")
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

        run(["git", "config", "core.hooksPath", str(hooks)], cwd=repo)

        # Plant 1 (T1): lightweight v0.1 tag REFUSED
        r = run(["git", "tag", "v0.1", c1], cwd=repo, check=False)
        assert r.returncode != 0 and "T1:" in r.stderr and "annotated" in r.stderr, r.stderr
        print("PASS plant 1 (T1): lightweight v0.1 tag refused")

        # Plant 2 (T1): annotated v0.1 without staging/verdicts REFUSED
        r = run(["git", "tag", "-a", "v0.1", "-m", "rel", c1], cwd=repo, check=False)
        assert r.returncode != 0 and "T1:" in r.stderr and "not staged" in r.stderr, r.stderr
        print("PASS plant 2 (T1): unstaged annotated v0.1 refused")

        # Stage c1, add osw PASS + phasec FAIL -> REFUSED
        staging.write_text(
            "rev\tstore_path\ttraces_sha256\tall_sha256\tseal_ts\tpkgreg_pin\n"
            f"{c1}\t/tmp/s\ta\tb\t1\tc\n",
            encoding="utf-8",
        )
        q1 = qual / c1[:11]
        q1.mkdir()
        (q1 / "osw.verdict").write_text(f"{c1} PASS /tmp/o.log\n", encoding="utf-8")
        (q1 / "phasec.verdict").write_text(f"{c1} FAIL /tmp/p.log\n", encoding="utf-8")

        # Plant 3 (T1): failing phasec verdict -> REFUSED
        r = run(["git", "tag", "-a", "v0.1", "-m", "rel", c1], cwd=repo, check=False)
        assert r.returncode != 0 and "T1:" in r.stderr and "not PASS" in r.stderr, r.stderr
        print("PASS plant 3 (T1): failing phasec verdict refused")

        # Plant 4 (T1): wrong-rev verdict -> REFUSED
        (q1 / "phasec.verdict").write_text(f"{c2} PASS /tmp/p.log\n", encoding="utf-8")
        r = run(["git", "tag", "-a", "v0.1", "-m", "rel", c1], cwd=repo, check=False)
        assert r.returncode != 0 and "T1:" in r.stderr and "not PASS" in r.stderr, r.stderr
        print("PASS plant 4 (T1): wrong-rev verdict refused")

        # Plant 5 (T1): valid staged + both PASS verdicts -> ACCEPTED
        (q1 / "phasec.verdict").write_text(f"{c1} PASS /tmp/p.log\n", encoding="utf-8")
        t0 = time.perf_counter()
        run(["git", "tag", "-a", "v0.1", "-m", "release v0.1", c1], cwd=repo)
        dt_create = time.perf_counter() - t0
        assert run(["git", "rev-parse", "v0.1^{commit}"], cwd=repo).stdout.strip() == c1
        print(f"PASS plant 5 (T1): valid annotated v0.1 accepted ({dt_create*1000:.1f} ms)")

        # Plant 6 (T0): move via git tag -f REFUSED
        r = run(["git", "tag", "-f", "-a", "v0.1", "-m", "move", c2], cwd=repo, check=False)
        assert r.returncode != 0 and "T0:" in r.stderr and "cannot be moved" in r.stderr, r.stderr
        print("PASS plant 6 (T0): move via git tag -f refused")

        # Plant 7 (T0): move via git update-ref (old=ZERO) REFUSED
        r = run(["git", "update-ref", "refs/tags/v0.1", c2], cwd=repo, check=False)
        assert r.returncode != 0 and "T0:" in r.stderr and "cannot be moved" in r.stderr, r.stderr
        print("PASS plant 7 (T0): move via update-ref refused")

        # Plant 8 (T0 + L1): delete via git tag -d and git update-ref -d REFUSED
        r = run(["git", "tag", "-d", "v0.1"], cwd=repo, check=False)
        assert r.returncode != 0 and "T0:" in r.stderr and "cannot be deleted" in r.stderr, r.stderr
        r = run(["git", "update-ref", "-d", "refs/tags/v0.1"], cwd=repo, check=False)
        assert r.returncode != 0 and "T0:" in r.stderr and "cannot be deleted" in r.stderr, r.stderr
        print("PASS plant 8 (T0+L1): delete via tag -d and update-ref -d refused")

        # Plant 9 (T0 + L1): pack-refs --all then delete/move REFUSED
        run(["git", "-c", "core.hooksPath=/dev/null", "pack-refs", "--all"], cwd=repo)
        r = run(["git", "tag", "-d", "v0.1"], cwd=repo, check=False)
        assert r.returncode != 0 and "T0:" in r.stderr and "cannot be deleted" in r.stderr, r.stderr
        r = run(["git", "update-ref", "refs/tags/v0.1", c2], cwd=repo, check=False)
        assert r.returncode != 0 and "T0:" in r.stderr and "cannot be moved" in r.stderr, r.stderr
        print("PASS plant 9 (T0+L1): packed-refs delete & move refused")

        # Plant 10: non-v* tag untouched
        run(["git", "tag", "tmp-tag", c1], cwd=repo)
        run(["git", "tag", "-f", "tmp-tag", c2], cwd=repo)
        run(["git", "tag", "-d", "tmp-tag"], cwd=repo)
        print("PASS plant 10: non-v* tag create/move/delete untouched")

        print("ALL 10/10 PLANTS PASSED")
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    main()
