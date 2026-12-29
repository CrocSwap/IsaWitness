#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""tools/checks/release_cut.py  (Doug D2467 P3)

Cuts a local, immutable annotated release tag (v0.N or v0.N.M) on IsaWitness:
  1. Validates tag format (`v0.N` or `v0.N.M`) and checks tag does not already exist.
  2. Verifies candidate commit is on `main` (for v0.N) or `rel/v0.N` (for v0.N.M).
  3. Reads the sealed store staging row for `rev` from `releases-staging.tsv`
     and VERIFIES `traces.sha256` and `all.sha256` digests + `sha256sum -c` over
     `store_path` (M2: refuses any tampered or mismatched store).
  4. Runs or reads consumer qualification (`relqual-consumer.sh <rev>` or `--qual-out`)
     and REFUSES unless exit code is 0 (for `--qual-cmd`) and there is EXACTLY ONE
     `osw_qual <rev> PASS <log>` and ONE `phasec_qual <rev> PASS <log>` bound to `rev` (M1).
  5. Generates `RELEASE-<tag>.md` via `release_changelog.py` (to a temp path under `--dry-run`, L2).
  6. Creates the local annotated git tag (`git tag -a`, rule 1) and atomically rewrites
     `~/fleet/rw/land-store/releases.tsv` via tmp+replace (L1).
"""
import argparse
import hashlib
import os
import re
import subprocess
import sys
import tempfile
from datetime import datetime, timezone
from pathlib import Path

TAG_RE = re.compile(r"^v0\.([1-9][0-9]*)(?:\.([1-9][0-9]*))?$")
CHANGELOG_PY = Path(__file__).resolve().parent / "release_changelog.py"
DEFAULT_REPO = os.path.expanduser("~/fleet/repos/IsaWitness")
DEFAULT_STORE = os.path.expanduser("~/fleet/rw/land-store")

RELEASES_HEADER = (
    "tag\trev\tbase_tag\tstore_path\ttraces_sha256\tall_sha256\t"
    "seal_ts\tpkgreg_pin\tosw_qual\tphasec_qual\tchangelog_path\tchangelog_sha256\n"
)


def git(repo, *args, check=True, env=None):
    r = subprocess.run(["git", "-C", str(repo), *args], capture_output=True, text=True, env=env)
    if check and r.returncode != 0:
        raise RuntimeError(f"git {' '.join(args)} failed (rc={r.returncode}): {(r.stderr or r.stdout).strip()}")
    return r


def load_tsv(path: Path):
    if not path.is_file():
        return []
    lines = [ln for ln in path.read_text(encoding="utf-8").splitlines() if ln.strip()]
    if len(lines) < 2:
        return []
    head = lines[0].split("\t")
    return [dict(zip(head, ln.split("\t"))) for ln in lines[1:]]


def parse_qual_strict(text: str, want_rev: str):
    """M1: require exactly one line per consumer, bound to want_rev:
       osw_qual <rev> PASS|FAIL <log>
       phasec_qual <rev> PASS|FAIL <log>
    """
    found = {"osw_qual": [], "phasec_qual": []}
    for ln in text.splitlines():
        parts = ln.strip().split()
        if parts and parts[0] in found:
            if len(parts) < 3:
                return None, f"malformed {parts[0]} line: {ln!r}"
            found[parts[0]].append((parts[1], parts[2], parts[3] if len(parts) >= 4 else "-"))
    verdicts = {}
    for k in ("osw_qual", "phasec_qual"):
        if len(found[k]) != 1:
            return None, f"expected exactly 1 {k} line, got {len(found[k])}"
        got_rev, status, logp = found[k][0]
        if got_rev != want_rev:
            return None, f"{k} rev mismatch (got {got_rev}, need {want_rev})"
        if status != "PASS":
            return None, f"{k} is {status} (need PASS; log={logp})"
        verdicts[k] = (status, logp)
    return verdicts, None


def verify_sealed_store(store_path: Path, want_traces_sha: str, want_all_sha: str):
    """M2: verify sealed store manifest hashes and contents via sha256sum -c.
    Supports istore-lf sibling manifests (<store_path>.traces.sha256 / .all.sha256)
    as well as in-directory manifests; refuses absolute or '..' paths (N2)."""
    if not store_path.is_dir():
        return f"store_path does not exist: {store_path}"
    for fname, want in (("traces.sha256", want_traces_sha), ("all.sha256", want_all_sha)):
        sib = Path(f"{store_path}.{fname}")
        mf = sib if sib.is_file() else (store_path / fname)
        if not mf.is_file():
            return f"missing manifest {sib} (or {store_path / fname})"
        raw_bytes = mf.read_bytes()
        got = hashlib.sha256(raw_bytes).hexdigest()
        if got != want:
            return f"{fname} sha256 mismatch (got {got[:12]}, staging {want[:12]})"
        for ln in raw_bytes.decode("utf-8", errors="replace").splitlines():
            if not ln.strip():
                continue
            parts = ln.split(None, 1)
            if len(parts) != 2:
                return f"malformed line in {mf}: {ln[:80]!r}"
            rel = parts[1].lstrip("*")
            if rel.startswith("/") or ".." in Path(rel).parts:
                return f"unsafe path in {mf}: {rel!r}"
        r = subprocess.run(["sha256sum", "-c", "--quiet", str(mf)],
                           cwd=str(store_path), capture_output=True, text=True, timeout=600)
        if r.returncode != 0:
            err = (r.stderr or r.stdout).strip().splitlines()[:3]
            return f"{fname} verification failed in {store_path}: {'; '.join(err)}"
    return None


def atomic_append_tsv(path: Path, header: str, row: str):
    """L1: atomically write updated TSV via tmp file + os.replace."""
    existing = path.read_text(encoding="utf-8") if path.is_file() else header
    if not existing.endswith("\n"):
        existing += "\n"
    fd, tmp = tempfile.mkstemp(prefix=f".{path.name}.", suffix=".tmp", dir=str(path.parent))
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as f:
            f.write(existing + row)
        os.chmod(tmp, 0o644)
        os.replace(tmp, path)
    except Exception:
        try:
            os.unlink(tmp)
        except OSError:
            pass
        raise


def main():
    ap = argparse.ArgumentParser(description="Doug D2467 local release cutter")
    ap.add_argument("--tag", required=True, help="Release tag, e.g. v0.1 or v0.1.1")
    ap.add_argument("--rev", required=True, help="Candidate commit/branch to tag")
    ap.add_argument("--base-tag", default="-", help="Previous release tag (or '-' for v0.1)")
    ap.add_argument("--repo", default=DEFAULT_REPO)
    ap.add_argument("--store-dir", default=DEFAULT_STORE)
    ap.add_argument("--qual-cmd", help="Path to sve-v relqual-consumer.sh")
    ap.add_argument("--qual-out", help="File containing pre-run relqual-consumer.sh output")
    ap.add_argument("--dry-run", action="store_true")
    args = ap.parse_args()

    m = TAG_RE.match(args.tag)
    if not m:
        print(f"release_cut: REFUSED bad tag format {args.tag!r} (expected v0.N or v0.N.M)", file=sys.stderr)
        return 1
    is_patch = m.group(2) is not None

    repo = Path(args.repo)
    store_dir = Path(args.store_dir)
    staging_tsv = store_dir / "releases-staging.tsv"
    releases_tsv = store_dir / "releases.tsv"
    changelogs_dir = store_dir / "changelogs"

    # 1. Resolve commit & check tag does not already exist
    rev = git(repo, "rev-parse", "--verify", f"{args.rev}^{{commit}}").stdout.strip()
    if git(repo, "rev-parse", "-q", "--verify", f"refs/tags/{args.tag}", check=False).returncode == 0:
        print(f"release_cut: REFUSED tag {args.tag} already exists", file=sys.stderr)
        return 1

    # 2. Verify commit lineage (main for v0.N, rel/v0.N for v0.N.M)
    want_ref = f"refs/heads/rel/v0.{m.group(1)}" if is_patch else "refs/heads/main"
    if git(repo, "merge-base", "--is-ancestor", rev, want_ref, check=False).returncode != 0:
        print(f"release_cut: REFUSED {rev[:11]} is not an ancestor of {want_ref}", file=sys.stderr)
        return 1

    # 3. Look up and VERIFY sealed store in releases-staging.tsv (M2)
    staged = [r for r in load_tsv(staging_tsv) if r.get("rev") == rev]
    if not staged:
        print(f"release_cut: REFUSED no sealed store row for {rev} in {staging_tsv}", file=sys.stderr)
        return 1
    st = staged[-1]
    for col in ("store_path", "traces_sha256", "all_sha256", "seal_ts", "pkgreg_pin"):
        if not st.get(col):
            print(f"release_cut: REFUSED missing {col} in {staging_tsv} for {rev}", file=sys.stderr)
            return 1
    store_err = verify_sealed_store(Path(st["store_path"]), st["traces_sha256"], st["all_sha256"])
    if store_err:
        print(f"release_cut: REFUSED store integrity check failed: {store_err}", file=sys.stderr)
        return 1

    # 4. Consumer qualification (M1: rev-bound, exact-one verdict line, rc==0 for --qual-cmd)
    if args.qual_out:
        qual_txt = Path(args.qual_out).read_text(encoding="utf-8")
    elif args.qual_cmd:
        r_q = subprocess.run([args.qual_cmd, rev], capture_output=True, text=True)
        if r_q.returncode != 0:
            print(f"release_cut: REFUSED qual-cmd exited rc={r_q.returncode}", file=sys.stderr)
            return 1
        qual_txt = r_q.stdout + "\n" + r_q.stderr
    else:
        print("release_cut: REFUSED must provide --qual-cmd or --qual-out", file=sys.stderr)
        return 1
    verdicts, q_err = parse_qual_strict(qual_txt, rev)
    if q_err:
        print(f"release_cut: REFUSED qualification: {q_err}", file=sys.stderr)
        return 1
    osw_str = f"PASS:{verdicts['osw_qual'][1]}"
    phasec_str = f"PASS:{verdicts['phasec_qual'][1]}"

    # 5. Generate changelog (L2: write to temp path under --dry-run)
    existing = {r["tag"]: r for r in load_tsv(releases_tsv)}
    tmp_cl_dir = tempfile.TemporaryDirectory(prefix="relcut-dry-") if args.dry_run else None
    try:
        if args.dry_run:
            cl_path = Path(tmp_cl_dir.name) / f"RELEASE-{args.tag}.md"
        else:
            changelogs_dir.mkdir(parents=True, exist_ok=True)
            cl_path = changelogs_dir / f"RELEASE-{args.tag}.md"

        if args.base_tag != "-":
            if args.base_tag not in existing:
                print(f"release_cut: REFUSED base tag {args.base_tag} not found in {releases_tsv}", file=sys.stderr)
                return 1
            base_row = existing[args.base_tag]
            r_cl = subprocess.run(
                [
                    sys.executable, str(CHANGELOG_PY),
                    "--old-store", base_row["store_path"],
                    "--new-store", st["store_path"],
                    "--old-tag", args.base_tag,
                    "--new-tag", args.tag,
                    "--old-rev", base_row["rev"],
                    "--new-rev", rev,
                    "--out", str(cl_path),
                ],
                capture_output=True, text=True,
            )
            if r_cl.returncode != 0:
                print(f"release_cut: REFUSED changelog failed:\n{r_cl.stderr}\n{r_cl.stdout}", file=sys.stderr)
                return 1
            cl_sha = hashlib.sha256(cl_path.read_bytes()).hexdigest()
        else:
            ts = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
            md = (
                f"# Release Changelog: {args.tag} (Initial Release)\n\n"
                f"- **Tag:** `{args.tag}` (`{rev[:11]}`)\n"
                f"- **Store:** `{st['store_path']}`\n"
                f"- **pkgreg_pin:** `{st['pkgreg_pin']}`\n"
                f"- **Qualification:** `osw_qual={osw_str}`, `phasec_qual={phasec_str}`\n"
                f"- **Generated:** `{ts}`\n"
            )
            cl_path.write_text(md, encoding="utf-8")
            cl_sha = hashlib.sha256(md.encode("utf-8")).hexdigest()

        if args.dry_run:
            print(f"release_cut: DRY-RUN OK {args.tag} -> {rev[:11]} (changelog {cl_sha[:12]})")
            return 0
    finally:
        if tmp_cl_dir is not None:
            tmp_cl_dir.cleanup()

    # 6. Create local annotated git tag (rule 1: local only, never pushed) + atomic releases.tsv update (L1)
    # D4795: tags are public. Their text has hashes, versions and PASS only; the paths stay in releases.tsv.
    tag_msg = (
        f"IsaWitness release {args.tag}\n\n"
        f"rev: {rev}\n"
        f"base_tag: {args.base_tag}\n"
        f"traces_sha256: {st['traces_sha256']}\n"
        f"all_sha256: {st['all_sha256']}\n"
        f"seal_ts: {st['seal_ts']}\n"
        f"pkgreg_pin: {st['pkgreg_pin']}\n"
        "osw_qual: PASS\n"
        "phasec_qual: PASS\n"
        f"changelog_sha256: {cl_sha}\n"
    )
    # git takes these variables before user.name, so set them here: no name or time zone from the environment.
    tagger = {"GIT_COMMITTER_NAME": "Release", "GIT_COMMITTER_EMAIL": "release@invalid", "TZ": "UTC"}
    env = {k: v for k, v in os.environ.items() if k != "GIT_COMMITTER_DATE"}
    git(repo, "tag", "-a", args.tag, "-m", tag_msg, rev, env={**env, **tagger})

    row = "\t".join([
        args.tag, rev, args.base_tag, st["store_path"], st["traces_sha256"],
        st["all_sha256"], st["seal_ts"], st["pkgreg_pin"],
        osw_str, phasec_str, str(cl_path), cl_sha,
    ]) + "\n"
    atomic_append_tsv(releases_tsv, RELEASES_HEADER, row)

    print(f"release_cut: TAGGED {args.tag} -> {rev[:11]} (changelog {cl_sha[:12]}, registry {releases_tsv})")
    return 0


if __name__ == "__main__":
    sys.exit(main())
