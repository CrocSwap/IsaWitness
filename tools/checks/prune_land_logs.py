#!/usr/bin/env python3
"""Safe land-store log pruner.

Never deletes any log in ~/fleet/rw/land-store/logs/ that is referenced by an active
row in ~/fleet/rw/land-store/times.tsv. With --compact-current <worktree>, first rewrites
times.tsv atomically (under land.lock) to keep only rows matching current build keys (and
existing logs), then prunes only logs no longer referenced by times.tsv.

Default is --dry-run. Pass --apply to actually rewrite times.tsv and delete unreferenced logs.
"""
import argparse
import fcntl
import os
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import rwcheck  # noqa: E402

LOCK_PATH = Path("/home/doug/fleet/rw/land.lock")


def main():
    ap = argparse.ArgumentParser(description="Safely prune unreferenced land-store logs.")
    ap.add_argument("--compact-current", metavar="WORKTREE",
                    help="Drop historical (non-current-key) rows from times.tsv before pruning logs.")
    ap.add_argument("--keep-recent", type=int, default=20,
                    help="Always keep at least the N newest log files (default: 20).")
    ap.add_argument("--apply", action="store_true",
                    help="Actually rewrite times.tsv / delete unreferenced logs (default: dry-run).")
    args = ap.parse_args()

    if not rwcheck.TIMES.is_file():
        print(f"No times.tsv at {rwcheck.TIMES}")
        return 0

    lock_f = LOCK_PATH.open("a+") if args.apply else None
    try:
        if lock_f is not None:
            fcntl.flock(lock_f.fileno(), fcntl.LOCK_EX)

        lines = rwcheck.TIMES.read_text().splitlines()
        kept_lines = lines
        if args.compact_current:
            keys = rwcheck.trace_keys(args.compact_current)
            kept_lines = []
            for ln in lines:
                f = ln.split("\t")
                if len(f) == 6 and f[3] == rwcheck.CORE_TAG and keys.get(f[0]) == f[1]:
                    if "/" not in f[4] and (rwcheck.LAND_LOGS / f[4]).is_file():
                        kept_lines.append(ln)
            print(f"times.tsv: {len(lines)} -> {len(kept_lines)} current-key rows")

        referenced = set()
        for ln in kept_lines:
            f = ln.split("\t")
            if len(f) == 6 and "/" not in f[4]:
                referenced.add(f[4])

        all_logs = sorted(
            [p for p in rwcheck.LAND_LOGS.iterdir() if p.is_file()],
            key=lambda p: p.stat().st_mtime,
            reverse=True,
        )
        protected = set(referenced) | {p.name for p in all_logs[: max(0, args.keep_recent)]}
        to_delete = [p for p in all_logs if p.name not in protected]
        freed_bytes = sum(p.stat().st_size for p in to_delete)
        print(f"logs: total={len(all_logs)} referenced={len(referenced)} protected={len(protected)} "
              f"prunable={len(to_delete)} ({freed_bytes / (1024**3):.2f} GiB)")

        if not args.apply:
            print("dry-run: pass --apply to execute")
            return 0

        if args.compact_current and len(kept_lines) != len(lines):
            tmp = rwcheck.TIMES.with_suffix(".tsv.prunetmp")
            tmp.write_text("\n".join(kept_lines) + ("\n" if kept_lines else ""))
            os.replace(tmp, rwcheck.TIMES)
            print(f"rewrote {rwcheck.TIMES} atomically ({len(kept_lines)} rows)")

        for p in to_delete:
            p.unlink()
        print(f"deleted {len(to_delete)} unreferenced log(s) ({freed_bytes / (1024**3):.2f} GiB freed)")
        return 0
    finally:
        if lock_f is not None:
            fcntl.flock(lock_f.fileno(), fcntl.LOCK_UN)
            lock_f.close()


if __name__ == "__main__":
    sys.exit(main())
