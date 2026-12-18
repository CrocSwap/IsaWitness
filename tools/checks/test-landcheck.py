#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Self-contained plant tests for tools/checks/landcheck (Doug D2452)."""
import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

LANDCHECK = Path(__file__).resolve().parent / "landcheck"


def run(cmd, cwd=None, check=True):
    r = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True)
    if check and r.returncode != 0:
        raise RuntimeError(f"cmd {cmd} failed (rc={r.returncode}):\n{r.stdout}\n{r.stderr}")
    return r


def main():
    tmp = Path(tempfile.mkdtemp(prefix="test-landcheck-"))
    try:
        bare = tmp / "repo.git"
        work = tmp / "work"
        stamps = tmp / "stamps"
        run(["git", "init", "--bare", "-b", "main", str(bare)])
        run(["git", "clone", str(bare), str(work)])
        run(["git", "config", "user.name", "launch-1"], cwd=work)
        run(["git", "config", "user.email", "launch-1@test"], cwd=work)

        # Minimal committed tools/checks/{landcheck,rwcheck.py} in main
        chk = work / "tools" / "checks"
        chk.mkdir(parents=True)
        shutil.copy2(LANDCHECK, chk / "landcheck")
        (chk / "rwcheck.py").write_text(
            "#!/usr/bin/env python3\n"
            "import sys, pathlib\n"
            "wt = pathlib.Path(sys.argv[2])\n"
            "if (wt / 'BAD').exists():\n"
            "    print('REJECT C15 banned-tactics: BAD marker')\n"
            "    sys.exit(1)\n"
            "print('rwcheck static: ADMITTED')\n",
            encoding="utf-8",
        )
        run(["git", "add", "."], cwd=work)
        run(["git", "commit", "-m", "init"], cwd=work)
        run(["git", "push", "origin", "main"], cwd=work)
        main_sha = run(["git", "rev-parse", "HEAD"], cwd=work).stdout.strip()

        # Good candidate branch
        run(["git", "checkout", "-b", "cand-good"], cwd=work)
        (work / "ok.txt").write_text("ok\n", encoding="utf-8")
        run(["git", "add", "ok.txt"], cwd=work)
        run(["git", "commit", "-m", "good"], cwd=work)
        run(["git", "push", "origin", "cand-good"], cwd=work)
        good_sha = run(["git", "rev-parse", "HEAD"], cwd=work).stdout.strip()

        # Second good candidate (for wrong-SHA plant)
        run(["git", "checkout", "-b", "cand-other", "main"], cwd=work)
        (work / "other.txt").write_text("other\n", encoding="utf-8")
        run(["git", "add", "other.txt"], cwd=work)
        run(["git", "commit", "-m", "other"], cwd=work)
        run(["git", "push", "origin", "cand-other"], cwd=work)
        other_sha = run(["git", "rev-parse", "HEAD"], cwd=work).stdout.strip()

        # Bad candidate (fails static)
        run(["git", "checkout", "-b", "cand-bad", "main"], cwd=work)
        (work / "BAD").write_text("bad\n", encoding="utf-8")
        run(["git", "add", "BAD"], cwd=work)
        run(["git", "commit", "-m", "bad"], cwd=work)
        run(["git", "push", "origin", "cand-bad"], cwd=work)
        bad_sha = run(["git", "rev-parse", "HEAD"], cwd=work).stdout.strip()

        # Plant 1: missing stamp -> REFUSED
        r = run([sys.executable, str(LANDCHECK), "--verify", good_sha, main_sha,
                 "--repo", str(bare), "--stamp-dir", str(stamps)], check=False)
        assert r.returncode == 1 and "no stamp" in r.stdout, f"Plant 1 failed: {r.stdout} {r.stderr}"
        print("PASS plant 1: missing stamp refused")

        # Run landcheck on cand-good -> PASS stamp
        r = run([sys.executable, str(LANDCHECK), "cand-good",
                 "--repo", str(bare), "--stamp-dir", str(stamps)])
        assert "landcheck: PASS" in r.stdout
        r = run([sys.executable, str(LANDCHECK), "--verify", good_sha, main_sha,
                 "--repo", str(bare), "--stamp-dir", str(stamps)])
        assert "OK" in r.stdout
        print("PASS plant 2: valid PASS stamp accepted")

        # Plant 3: stamp for another SHA (copied to other_sha.json) -> REFUSED
        shutil.copy2(stamps / f"{good_sha}.json", stamps / f"{other_sha}.json")
        r = run([sys.executable, str(LANDCHECK), "--verify", other_sha, main_sha,
                 "--repo", str(bare), "--stamp-dir", str(stamps)], check=False)
        assert r.returncode == 1 and "commit mismatch" in r.stdout, f"Plant 3 failed: {r.stdout}"
        print("PASS plant 3: stamp for another SHA refused")

        # Plant 4: FAIL stamp from failing static check -> REFUSED
        r = run([sys.executable, str(LANDCHECK), "cand-bad",
                 "--repo", str(bare), "--stamp-dir", str(stamps)], check=False)
        assert r.returncode == 1 and "landcheck: FAIL" in r.stdout, f"Plant 4 run failed: {r.stdout}"
        r = run([sys.executable, str(LANDCHECK), "--verify", bad_sha, main_sha,
                 "--repo", str(bare), "--stamp-dir", str(stamps)], check=False)
        assert r.returncode == 1 and "result is 'FAIL'" in r.stdout, f"Plant 4 verify failed: {r.stdout}"
        print("PASS plant 4: FAIL stamp refused")

        # Plant 5: stale checker sha -> REFUSED
        st_path = stamps / f"{good_sha}.json"
        d = json.loads(st_path.read_text(encoding="utf-8"))
        d["checker"] = "0" * 64
        st_path.write_text(json.dumps(d), encoding="utf-8")
        r = run([sys.executable, str(LANDCHECK), "--verify", good_sha, main_sha,
                 "--repo", str(bare), "--stamp-dir", str(stamps)], check=False)
        assert r.returncode == 1 and "checker stale" in r.stdout, f"Plant 5 failed: {r.stdout}"
        print("PASS plant 5: stale checker sha refused")

        print("ALL 5/5 PLANTS PASSED")
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    main()
