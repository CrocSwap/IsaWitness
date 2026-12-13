#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Dev build (D708): build a branch's changed modules and their dependents the way `land` times them, and report
per-module A725-seconds. Tooling, not a gate: nothing calls it automatically and `land` remains the enforcing check.
Run through tools/checks/devbuild.sh, which takes this file and rwcheck.py from the base ref (the land's code).

  devbuild.py <worktree> <base>

Builds `lake build <changed + dependents>` in <worktree> (its working tree) to see that the change compiles
(D730: the land is the only check and the only timing measurement). Lean processes are pinned by the land's pinner
(rwcheck.pin_and_watch) to the cores in DEVBUILD_CORES (default: all 20, A725 first, core 0 last among them; give a
subset, e.g. 5-9,15-19, to stay off cores lent to others). Lake's job pool is the number of those cores. The build
is stopped after DEVBUILD_TIMEOUT seconds (default 600, rule 8).
Per-module times are printed in A725-seconds (as measured on A725, x2.3 otherwise) for information only: a module
the land may find over 60 is marked `>60?`, but only a build failure or a timeout gives exit 1."""
import os, signal, subprocess, sys, tempfile, threading, time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import rwcheck as rw                                            # noqa: E402  (the land's own code)

WARN_S = 45.0


def core_list(text, parts):
    out = []
    for piece in text.split(","):
        a, _, b = piece.partition("-")
        out += list(range(int(a), int(b or a) + 1))
    bad = [c for c in out if c not in parts]
    if bad:
        raise SystemExit(f"devbuild: DEVBUILD_CORES names cores this machine lacks: {bad}")
    return out


def main():
    worktree, base = os.path.realpath(sys.argv[1]), sys.argv[2]
    parts = rw.core_parts()
    cores = core_list(os.environ["DEVBUILD_CORES"], parts) if os.environ.get("DEVBUILD_CORES") else sorted(parts)
    timeout = float(os.environ.get("DEVBUILD_TIMEOUT", "600"))
    ns = rw.Namespaces(rw.show(worktree, "HEAD", rw.NAMESPACES))
    tree = rw.Tree(worktree, "HEAD", ns)
    mb = rw.git(worktree, "merge-base", "HEAD", base).strip()
    changed_paths = set(rw.git(worktree, "diff", "--name-only", mb).split())     # working tree vs the merge base
    dirty = rw.git(worktree, "status", "--porcelain", "--untracked-files=no").strip()
    if any(p.startswith(("model/", "vendor/")) or p in {"lakefile.toml", "lake-manifest.json", "lean-toolchain"}
           for p in changed_paths):
        print("devbuild: the branch changes model/, vendor/ or the toolchain: that is a cold build, which needs a "
              "window and the land, not a dev build", file=sys.stderr)
        return 2
    by_path = {path: m for m, (path, _) in tree.modules.items() if tree.kind(m) != "vendored-model"}
    changed = {by_path[p] for p in changed_paths if p in by_path}
    users = {}
    for m, deps in tree.imports.items():
        for d, _ in deps:
            users.setdefault(d, set()).add(m)
    targets, stack = set(changed), list(changed)
    while stack:                                                 # dependents within the branch
        for u in users.get(stack.pop(), ()):
            if u not in targets and tree.kind(u) != "vendored-model":
                targets.add(u)
                stack.append(u)
    print(f"devbuild: base {base} (merge base {mb[:11]}); {len(changed)} changed module(s), "
          f"{len(targets) - len(changed)} dependent(s); cores {','.join(map(str, cores))}; timeout {timeout:.0f} s"
          + ("; NOTE: uncommitted changes are built but `static` checks HEAD" if dirty else ""))
    if not targets:
        print("devbuild: no module changed; nothing to build")
        return 0
    log = Path(tempfile.mkstemp(prefix="devbuild-", suffix=".log")[1])
    env = {k: x for k, x in os.environ.items() if k != "LEAN_NUM_THREADS"}
    env["LEAN_NUM_THREADS"] = str(len(cores))                   # Lake's job pool = the pinned cores (lean gets -j1)
    t0, placed, timed_out = time.monotonic(), {}, []
    with log.open("w") as w:
        proc = subprocess.Popen(["lake", "build", *sorted(targets)], cwd=worktree, stdout=w, stderr=subprocess.STDOUT,
                                env=env, start_new_session=True)

        def stop():
            if proc.poll() is None:
                timed_out.append(True)
                os.killpg(proc.pid, signal.SIGTERM)             # our own process group, by its recorded pid
        timer = threading.Timer(timeout, stop)
        timer.start()
        try:
            rw.pin_and_watch(proc, {c: parts[c] for c in cores}, placed, worktree)
        finally:
            timer.cancel()
    wall = time.monotonic() - t0
    times = rw.log_times([log])
    rows = sorted(((rw.a725_seconds(t, parts.get(placed.get(m, -1)) == rw.A725_PART), m, placed.get(m, -1))
                   for m, t in times.items()), reverse=True)
    bad = 0
    print(f"devbuild: {len(times)} module(s) built in {wall:.1f} s wall (log {log})")
    for s, m, c in rows:
        flag = ">60?" if s > rw.MODULE_MAX_S else ">45?" if s > WARN_S else ""
        bad += s > rw.MODULE_MAX_S
        kind = "A725" if parts.get(c) == rw.A725_PART else f"x{rw.X925_TO_A725_WORST}"
        print(f"  {s:7.1f} A725-s  core {c:>2} ({kind})  {m}  {flag}".rstrip())
    if timed_out:
        print(f"REJECT devbuild: build stopped after {timeout:.0f} s (rule 8); see {log}")
        return 1
    if proc.returncode != 0:
        print(f"REJECT devbuild: lake build failed (rc {proc.returncode}); see {log}")
        return 1
    if bad:
        print(f"devbuild: note: {bad} module(s) over {rw.MODULE_MAX_S:.0f} A725-s here; the land measures C4 itself "
              f"(times on X925 are x{rw.X925_TO_A725_WORST}, an upper bound)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
