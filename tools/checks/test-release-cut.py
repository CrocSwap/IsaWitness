#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Self-contained plant tests for D2467 P3 tools/checks/release_cut.py (incl. M1, M2, L1, L2)."""
import hashlib
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

CUT = Path(__file__).resolve().parent / "release_cut.py"


def run(cmd, cwd=None, check=True, env=None):
    r = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, env=env)
    if check and r.returncode != 0:
        raise RuntimeError(f"cmd {cmd} failed (rc={r.returncode}):\n{r.stdout}\n{r.stderr}")
    return r


def make_sealed_store(d: Path):
    d.mkdir(parents=True, exist_ok=True)
    (d / "a.trace").write_text("trace1\n", encoding="utf-8")
    (d / "b.olean").write_text("olean1\n", encoding="utf-8")
    h_tr = hashlib.sha256((d / "a.trace").read_bytes()).hexdigest()
    h_ol = hashlib.sha256((d / "b.olean").read_bytes()).hexdigest()
    Path(f"{d}.traces.sha256").write_text(f"{h_tr}  a.trace\n", encoding="utf-8")
    Path(f"{d}.all.sha256").write_text(f"{h_tr}  a.trace\n{h_ol}  b.olean\n", encoding="utf-8")
    return (
        hashlib.sha256(Path(f"{d}.traces.sha256").read_bytes()).hexdigest(),
        hashlib.sha256(Path(f"{d}.all.sha256").read_bytes()).hexdigest(),
    )


def main():
    tmp = Path(tempfile.mkdtemp(prefix="test-relcut-"))
    try:
        repo = tmp / "repo"
        store = tmp / "land-store"
        pkg = tmp / "isaw-pkg-1"
        store.mkdir()
        run(["git", "init", "-b", "main", str(repo)])
        run(["git", "config", "user.name", "launch-1"], cwd=repo)
        run(["git", "config", "user.email", "launch-1@test"], cwd=repo)
        (repo / "x.txt").write_text("1\n", encoding="utf-8")
        run(["git", "add", "x.txt"], cwd=repo)
        run(["git", "commit", "-m", "c1"], cwd=repo)
        c1 = run(["git", "rev-parse", "HEAD"], cwd=repo).stdout.strip()
        (repo / "x.txt").write_text("2\n", encoding="utf-8")
        run(["git", "add", "x.txt"], cwd=repo)
        run(["git", "commit", "-m", "c2"], cwd=repo)
        c2 = run(["git", "rev-parse", "HEAD"], cwd=repo).stdout.strip()

        tr_sha, all_sha = make_sealed_store(pkg)

        q_ok = tmp / "qual-ok.txt"
        q_ok.write_text(f"osw_qual {c1} PASS /tmp/osw.log\nphasec_qual {c1} PASS /tmp/pc.log\n", encoding="utf-8")
        q_wrong_rev = tmp / "qual-wrong.txt"
        q_wrong_rev.write_text(f"osw_qual {c2} PASS /tmp/osw.log\nphasec_qual {c2} PASS /tmp/pc.log\n", encoding="utf-8")
        q_dup = tmp / "qual-dup.txt"
        q_dup.write_text(
            f"osw_qual {c1} FAIL /tmp/osw.log\nosw_qual {c1} PASS /tmp/osw.log\nphasec_qual {c1} PASS /tmp/pc.log\n",
            encoding="utf-8",
        )

        # Plant 1: missing staging row -> REFUSED
        r = run([sys.executable, str(CUT), "--tag", "v0.1", "--rev", c1,
                 "--repo", str(repo), "--store-dir", str(store), "--qual-out", str(q_ok)], check=False)
        assert r.returncode == 1 and "no sealed store row" in r.stderr, r.stderr
        print("PASS plant 1: missing sealed store row refused")

        (store / "releases-staging.tsv").write_text(
            "rev\tstore_path\ttraces_sha256\tall_sha256\tseal_ts\tpkgreg_pin\n"
            f"{c1}\t{pkg}\t{tr_sha}\t{all_sha}\t2026-12-18T05:00:00Z\tccc\n",
            encoding="utf-8",
        )

        # Plant 2 (M1): wrong rev qual file -> REFUSED
        r = run([sys.executable, str(CUT), "--tag", "v0.1", "--rev", c1,
                 "--repo", str(repo), "--store-dir", str(store), "--qual-out", str(q_wrong_rev)], check=False)
        assert r.returncode == 1 and "rev mismatch" in r.stderr, r.stderr
        print("PASS plant 2 (M1): wrong-rev qualification refused")

        # Plant 3 (M1): duplicate FAIL + PASS lines -> REFUSED
        r = run([sys.executable, str(CUT), "--tag", "v0.1", "--rev", c1,
                 "--repo", str(repo), "--store-dir", str(store), "--qual-out", str(q_dup)], check=False)
        assert r.returncode == 1 and "expected exactly 1" in r.stderr, r.stderr
        print("PASS plant 3 (M1): duplicate FAIL+PASS qualification refused")

        # Plant 4 (M2): tampered file inside sealed store -> REFUSED
        (pkg / "b.olean").write_text("TAMPERED\n", encoding="utf-8")
        r = run([sys.executable, str(CUT), "--tag", "v0.1", "--rev", c1,
                 "--repo", str(repo), "--store-dir", str(store), "--qual-out", str(q_ok)], check=False)
        assert r.returncode == 1 and "store integrity check failed" in r.stderr, r.stderr
        (pkg / "b.olean").write_text("olean1\n", encoding="utf-8")  # restore
        print("PASS plant 4 (M2): tampered sealed store refused")

        # Plant 5 (L2): --dry-run does not pollute store_dir/changelogs
        r = run([sys.executable, str(CUT), "--tag", "v0.1", "--rev", c1, "--dry-run",
                 "--repo", str(repo), "--store-dir", str(store), "--qual-out", str(q_ok)])
        assert "DRY-RUN OK" in r.stdout and not (store / "changelogs").exists()
        print("PASS plant 5 (L2): dry-run leaves store_dir/changelogs untouched")

        # Plant 6: valid cut -> TAGGED + releases.tsv row
        r = run([sys.executable, str(CUT), "--tag", "v0.1", "--rev", c1,
                 "--repo", str(repo), "--store-dir", str(store), "--qual-out", str(q_ok)],
                env={**os.environ, "GIT_COMMITTER_NAME": "agent-7", "GIT_COMMITTER_EMAIL": "agent-7@test",
                     "GIT_COMMITTER_DATE": "2001-01-01T00:00:00+0900", "TZ": "Asia/Tokyo"})
        assert "TAGGED v0.1" in r.stdout
        assert run(["git", "rev-parse", "v0.1^{commit}"], cwd=repo).stdout.strip() == c1
        rows = (store / "releases.tsv").read_text(encoding="utf-8").splitlines()
        assert len(rows) == 2 and rows[1].startswith(f"v0.1\t{c1}\t-\t{pkg}\t")
        # D4795: the tag is public: no folder name and no agent name in it (the paths are in releases.tsv)
        tag = run(["git", "cat-file", "tag", "v0.1"], cwd=repo).stdout
        assert "/" not in tag and str(store) not in tag and "launch-" not in tag, tag
        assert "\nosw_qual: PASS\nphasec_qual: PASS\n" in tag, tag
        when = re.search(r"^tagger Release <release@invalid> (\d+) \+0000$", tag, re.M)
        assert when and int(when[1]) > 1_700_000_000, tag
        print("PASS plant 6: valid v0.1 cut tagged + atomically written to releases.tsv")

        # Plant 7: duplicate tag -> REFUSED
        r = run([sys.executable, str(CUT), "--tag", "v0.1", "--rev", c1,
                 "--repo", str(repo), "--store-dir", str(store), "--qual-out", str(q_ok)], check=False)
        assert r.returncode == 1 and "already exists" in r.stderr, r.stderr
        print("PASS plant 7: duplicate tag refused")

        print("ALL 7/7 PLANTS PASSED")
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    main()
