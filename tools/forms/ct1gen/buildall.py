#!/usr/bin/env python3
"""ct-1: build every generated Forms module under ROOT in import order, one at a time (fbld.sh), waiting out
windows.tsv blackouts; writes buildall.tsv (module, rc, cpu line, first error)."""
import os, re, subprocess, sys, time
root = sys.argv[1]; out = sys.argv[2]
mods = {}
for d, _, fs in os.walk(os.path.join(root, "IsaWitness", "Forms")):
    for f in fs:
        if f.endswith(".lean"):
            p = os.path.join(d, f); m = os.path.relpath(p, root)[:-5].replace("/", ".")
            mods[m] = [x for x in re.findall(r"(?m)^public import (\S+)", open(p).read()) if x.startswith("IsaWitness.Forms.")]
done, order = set(), []
def visit(m):
    if m in done: return
    done.add(m)
    for x in mods.get(m, []): visit(x)
    order.append(m)
for m in sorted(mods): visit(m)
failed = set(); rebuilt = set()
def rebuilt_any(m):
    return {m} if any(x in rebuilt for x in mods.get(m, [])) else set()
with open(out, "w") as o:
    for m in order:
        if m not in mods: continue
        if any(x in failed for x in mods[m]):
            o.write(f"{m}\tskip\t\tdep failed\n"); o.flush(); failed.add(m); continue
        src = os.path.join(root, *m.split(".")) + ".lean"
        ob0 = os.path.join(os.environ.get("FB", "/tmp/ct1_fb"), *m.split(".")) + ".olean"
        if os.environ.get("SKIP_FRESH") and m not in rebuilt_any(m) and os.path.exists(ob0) and os.path.getmtime(ob0) > os.path.getmtime(src):
            o.write(f"{m}\tok\tfresh (skipped)\t\n"); o.flush(); continue
        rebuilt.add(m)
        while subprocess.call([os.path.expanduser("~/fleet/sprint/rewrite/ct1/blackout.sh")], stdout=subprocess.DEVNULL) != 0:
            time.sleep(20)
        t0 = time.time()
        r = subprocess.run([os.path.expanduser("~/fleet/sprint/rewrite/ct1/fbld.sh"), m], capture_output=True, text=True,
                           env=dict(os.environ, FW=root))
        txt = r.stdout + r.stderr
        cpu = next((l for l in txt.splitlines() if " cpu " in l), "")
        err = next((l.split(".lean:", 1)[-1][:200] for l in txt.splitlines() if "error" in l), "")
        ob = os.path.join(os.environ.get("FB", "/tmp/ct1_fb"), *m.split(".")) + ".olean"
        fresh = os.path.exists(ob) and os.path.getmtime(ob) >= t0 - 1
        if not err and not fresh: err = "no fresh olean written (rc %d)" % r.returncode
        ok = not err and "cpu" in cpu
        if not ok: failed.add(m)
        o.write(f"{m}\t{'ok' if ok else 'FAIL'}\t{cpu}\t{err}\n"); o.flush()
