#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""ModelIface G frame recorder (D578). Not run at land: it produces inputs/modeliface_g/frame.tsv, which
gen_frame.py (run at land, C11) turns into modules. Needs a built model and a built G engine.

  record.py order  ROOTS                 callee-first closure of ROOTS -> <work>/order.txt
  record.py sigs                         Sig modules for order.txt (provisional frame.tsv), built in order
  record.py rec    [--cores 15,16,...]   record every function's script in batches (one lean per batch and
                                         core, each under the per-process CPU cap), merge into frame.tsv
Environment: G_LEAN (lean binary), G_LP (LEAN_PATH: model oleans), G_WORK (scratch dir), G_TREE (the tree whose
IsaWitness/ sources and build/ oleans are used; its inputs/ and generated modules are written).
"""
import os, subprocess, sys, time
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor

LEAN = os.environ.get("G_LEAN", os.path.expanduser("~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean"))
WORK = Path(os.environ.get("G_WORK", "/tmp/g-rec"))
TREE = Path(os.environ.get("G_TREE", "."))
BUILD = TREE / "build"
LP = os.environ.get("G_LP", "") + ":" + str(BUILD)
CPU_CAP = 50                    # seconds of CPU per lean process (the 60 s enforcer, with margin)
REC_BUDGET_MS = 10000           # #g_recb starts no new function after this; slowest record seen 34.7 s (X925)
BATCH = 60                      # functions per record batch (split on a cap hit)
RECB = os.environ.get("G_RECB")   # dev override: a module defining #g_recb; default: #g_rec over the last sig
STOP = Path(os.path.expanduser("~/fleet/sprint/burn-5-scratch/STOP"))


PAUSES = Path(os.path.expanduser("~/fleet/sprint/burn-5-scratch/PAUSES"))
WINDOWS = Path(os.path.expanduser("~/fleet/sprint/rewrite/windows.tsv"))


def reserved(core, margin=60):
    """True while `core` is inside a reserved window of the fleet's windows.tsv (start_utc, end_utc, cores,
    owner, note), or of PAUSES (`HHMM-HHMM`, all cores), counting `margin` seconds before each start."""
    import calendar
    now = time.time()
    if WINDOWS.exists():
        for l in WINDOWS.read_text().splitlines()[1:]:
            p = l.split("\t")
            if len(p) < 3:
                continue
            try:
                a = calendar.timegm(time.strptime(p[0], "%Y-%m-%dT%H:%M:%SZ"))
                b = calendar.timegm(time.strptime(p[1], "%Y-%m-%dT%H:%M:%SZ"))
            except ValueError:
                continue
            cores = set()
            for part in p[2].split(","):
                lo, _, hi = part.partition("-")
                cores |= set(range(int(lo), int(hi or lo) + 1))
            if core in cores and a - margin <= now < b:
                return True
    if PAUSES.exists():
        hm = int(time.strftime("%H%M", time.gmtime(now + margin)))
        hm0 = int(time.strftime("%H%M", time.gmtime(now)))
        for l in PAUSES.read_text().split():
            a, b = (int(x) for x in l.split("-"))
            if a <= hm < b or a <= hm0 < b:
                return True
    return False


def wait_pauses(core):
    while reserved(core):
        time.sleep(15)


def lean(src, core, env=None, out=None):
    """Compile `src` (path relative to TREE) on `core`; write the olean when `out` is given."""
    wait_pauses(core)
    cmd = ["taskset", "-c", str(core), "timeout", "600", LEAN, "-j1"]   # CPU is capped by ulimit; wall is not
    if out:
        Path(out).parent.mkdir(parents=True, exist_ok=True)
        cmd += ["-o", str(out)]
    cmd.append(str(src))
    e = {**os.environ, "LEAN_PATH": LP, "LEAN_NUM_THREADS": "1", **(env or {})}
    t0 = time.time()
    p = subprocess.run(["bash", "-c", f"ulimit -t {CPU_CAP}; exec \"$@\"", "lean", *cmd], cwd=TREE, env=e,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    return p.returncode, p.stdout, time.time() - t0


def header(imports):
    return "module\n" + "".join(f"public import {i}\n" for i in imports) + "public section\nset_option Elab.async false\n"


def cmd_order(roots):
    WORK.mkdir(parents=True, exist_ok=True)
    src = WORK / "Order.lean"
    src.write_text(header(["IsaWitness.ModelIface.Summary.Frame.Lib", "ArmFull"]) + "#g_order\n")
    rc, out, dt = lean(src, 12, {"G_ROOTS": str(Path(roots).resolve()), "G_ORDER_OUT": str(WORK / "order.txt")})
    print(f"order rc={rc} {dt:.1f}s {out.strip()[-300:]}")


def cmd_sigs(core):
    fns = [l for l in (WORK / "order.txt").read_text().splitlines() if l]
    inp = TREE / "inputs/modeliface_g/frame.tsv"
    inp.parent.mkdir(parents=True, exist_ok=True)
    old = {}
    if inp.exists():
        for l in inp.read_text().splitlines():
            p = l.split("\t")
            old[p[0]] = l
    inp.write_text("".join((old.get(f) or f"{f}\t\t\t0") + "\n" for f in fns))
    subprocess.run([sys.executable, str(TREE / "tools/modeliface_g/gen_frame.py"), "--all"], cwd=TREE, check=True)
    k, fresh = 0, True
    while (TREE / f"IsaWitness/ModelIface/Summary/Data/Sig{k:02d}.lean").exists():
        src = f"IsaWitness/ModelIface/Summary/Data/Sig{k:02d}.lean"
        ol = BUILD / f"IsaWitness/ModelIface/Summary/Data/Sig{k:02d}.olean"
        if fresh and ol.exists() and ol.stat().st_mtime > (TREE / src).stat().st_mtime:
            k += 1
            continue
        fresh = False   # a rebuilt module invalidates every later one in the chain
        rc, out, dt = lean(src, core, out=ol)
        print(f"Sig{k:02d} rc={rc} {dt:.1f}s {out.strip()[-300:]}", flush=True)
        if rc != 0:
            sys.exit(1)
        k += 1
    (WORK / "lastsig.txt").write_text(f"IsaWitness.ModelIface.Summary.Data.Sig{k - 1:02d}\n")


def rec_batch(args):
    k, fns, cores, lastsig, d = args
    core = cores.get()
    try:
        (d / f"b{k}.in").write_text("\n".join(fns) + "\n")
        out = d / f"b{k}.tsv"
        if out.exists():
            out.unlink()
        src = d / f"B{k}.lean"
        src.write_text(header([RECB or lastsig]) + ("#g_recb\n" if RECB else "#g_rec\n"))
        rc, log, dt = lean(src, core, {"G_REC_IN": str(d / f"b{k}.in"), "G_REC_OUT": str(out),
                                       "G_REC_BUDGET_MS": str(REC_BUDGET_MS)})
    finally:
        cores.put(core)
    got = out.read_text().splitlines() if out.exists() else []
    return k, fns, rc, got, dt, log


def cmd_rec(cores):
    import queue
    fns = [l for l in (WORK / "order.txt").read_text().splitlines() if l]
    lastsig = (WORK / "lastsig.txt").read_text().strip()
    done = {}
    for old in sorted(WORK.glob("rec*/b*.tsv")):          # resume: results of earlier runs
        for l in old.read_text().splitlines():
            p = l.split("\t")
            if len(p) >= 5 and p[1] == "ok":
                done[p[0]] = p
    for f in (WORK / "capfail.txt").read_text().split() if (WORK / "capfail.txt").exists() else []:
        done[f] = [f, "FAIL", "", "", "0"]
    d = WORK / time.strftime("rec-%H%M%S", time.gmtime())
    d.mkdir(parents=True)
    todo = [f for f in fns if f not in done]
    print(f"resume: {len(done)} recorded earlier, {len(todo)} to go", flush=True)
    pending = [todo[i:i + BATCH] for i in range(0, len(todo), BATCH)]
    free = queue.Queue()
    for c in cores:
        free.put(c)
    seq = 0
    while pending and not STOP.exists():
        jobs = []
        for b in pending:
            jobs.append((seq, b, free, lastsig, d))
            seq += 1
        pending = []
        with ThreadPoolExecutor(len(cores)) as ex:
            for k, b, rc, got, dt, log in ex.map(rec_batch, jobs):
                for l in got:
                    p = l.split("\t")
                    done[p[0]] = p
                left = [f for f in b if f not in done]
                print(f"batch {k}: {len(b)} fns rc={rc} {dt:.1f}s recorded {len(b) - len(left)}", flush=True)
                if left and rc != 0:
                    # functions run in order: the first unrecorded one was running when the process died
                    # (CPU cap); it is not retried, so a heavy function costs one kill, not a bisection
                    done[left[0]] = [left[0], "FAIL", "", "", "0"]
                    print(f"  FAIL (rc {rc}) {left[0]}: {log.strip()[-200:]}", flush=True)
                    with open(WORK / "capfail.txt", "a") as cf:
                        cf.write(left[0] + "\n")
                    left = left[1:]
                if left:
                    pending.append(left)
    rows, fails = [], []
    for f in fns:
        p = done.get(f)
        if not p or p[1] != "ok":
            fails.append(f)
            rows.append(f"{f}\t\t\t0")
        else:
            rows.append(f"{f}\t{p[2]}\t{p[3]}\t{p[4]}")
    (TREE / "inputs/modeliface_g/frame.tsv").write_text("".join(r + "\n" for r in rows))
    (WORK / "fails.txt").write_text("".join(f + "\n" for f in fails))
    print(f"recorded {len(fns) - len(fails)} of {len(fns)}; FAIL {len(fails)}")


if __name__ == "__main__":
    a = sys.argv[1:]
    cores = [12]
    if "--cores" in a:
        cores = [int(c) for c in a[a.index("--cores") + 1].split(",")]
    if a[0] == "order":
        cmd_order(a[1])
    elif a[0] == "sigs":
        cmd_sigs(cores[0])
    elif a[0] == "rec":
        cmd_rec(cores)
