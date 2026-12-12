#!/usr/bin/env python3
"""R3b Isla side: run a cases file (id word pc sp nzcv x0..x30, hex) as ONE batched isla-footprint process
and print one JSON observation per case in the Lean runner's schema.
Per case: marker write, then GPR/SP/PC/NZCV seeds as IR assignments (those names are removed from the -R
seeds, which isla_reset_registers re-applies inside every footprint call), then zsharedisa_control_step.
Usage: isla_batch.py CASES.txt WORKDIR"""
import sys, os, re, json, time, subprocess
from pathlib import Path
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import isla_run as R
import bveval
from seeds import seeds as default_seeds
B = Path(os.environ["ISLA_TIER2_WORK"])
IR = Path(os.environ.get("ISLA_IR", B / "ir/a.ir")); CFG = Path(os.environ.get("ISLA_CONFIG", Path(__file__).resolve().parent.parent / "config/armv9p4-7d05816.toml"))
BIN = Path(os.environ.get("ISLA_BIN", B / "isla/target/release/isla-footprint"))
Z3 = os.environ["Z3_DIR"]
H = lambda s: int(s, 16)

def parse_cases(path):
    out = []
    for line in open(path):
        f = line.split()
        if not f: continue
        out.append({"id": f[0], "word": H(f[1]), "pc": H(f[2]), "sp": H(f[3]), "nzcv": H(f[4]), "x": [H(v) for v in f[5:36]]})
    return out

def program(cases, feats, want):
    step = R.program(cases[0]["word"], [(f, f in want) for f in feats], {i: 0 for i in range(32)}, IR)
    step = step[:step.index("\nregister zsharedisa_case")]
    st = [f + " = " + ("true" if f in want else "false") for f in feats]
    st += ["zfeatures : %unit", "zfeatures = zInitFeatureImpl(())", "zok : %bool"]
    for i, c in enumerate(cases):
        st += [f"zsharedisa_case = 0x{i:08x}"]
        st += [f"zR{r} = 0x{c['x'][r]:016x}" for r in range(31)]
        st += [f"zSP_EL0 = 0x{c['sp']:016x}", f"z_PC = 0x{c['pc']:016x}", "z__BranchTaken = false"]
        st += [f"zPSTATE.z{n} = 0b{(c['nzcv'] >> (3 - k)) & 1}" for k, n in enumerate("NZCV")]
        st += [f"zok = zsharedisa_control_step(0x{c['word']:08x})", "zsharedisa_res = zok"]
    st += ["return = true", "goto END"]; fail = len(st); st += ["return = false"]; end = len(st); st += ["end"]
    st = [s.replace("FAIL", str(fail)).replace("END", str(end)) for s in st]
    return step + "\nregister zsharedisa_case : %bv32\nregister zsharedisa_res : %bool\nval zsharedisa_batch : (%bv32) -> %bool\nfn zsharedisa_batch(zunused) {\n  " + ";\n  ".join(st) + ";\n}\n"

WR = re.compile(r"\(write-reg \|(R\d+|SP_EL0|_PC)\| nil (#x[0-9a-fA-F]+|v\d+|\([^()]*\))\)")
PS = re.compile(r"\(write-reg \|PSTATE\| [^\n]*")
# Exception-state registers (R3b review item 1): last write per register; unwritten = null (Lean must leave it unchanged).
SYSREGS = [f"{r}_EL{n}" for r in ("ESR", "ELR", "FAR", "SPSR") for n in (1, 2, 3)]
SYSW = re.compile(r"\(write-reg \|((?:ESR|ELR|FAR|SPSR)_EL[123])\| (?:nil|\(\(_ field \|bits\|\)\)) (?:\(_ struct \(\|bits\| (#x[0-9a-fA-F]+|v\d+)\)\)|(#x[0-9a-fA-F]+|v\d+))\)")
def field(text, name):
    m = re.search(r"\(\|" + name + r"\| (#b[01]+|v\d+)\)", text)
    return m.group(1) if m else None

MEMW = re.compile(r"^\s*\(write-mem .* (#x[0-9a-fA-F]+|v\d+) (#x[0-9a-fA-F]+|v\d+) (\d+)\)\s*$")
MEMR = re.compile(r"^\s*\(read-mem (#x[0-9a-fA-F]+|v\d+) .* (#x[0-9a-fA-F]+|v\d+) (\d+)\)\s*$")
def mem_events(seg, ev=None):
    out = []
    for line in seg.splitlines():
        m = MEMW.match(line)
        if m:
            a, v, n = m.groups()
            r = ev.ev(v) if (ev and not v.startswith("#x")) else None
            val = hex(H(v[2:])) if v.startswith("#x") else (hex(r[0]) if isinstance(r, tuple) else "?")
            out.append(["w", H(a[2:]) if a.startswith("#x") else a, int(n), val]); continue
        m = MEMR.match(line)
        if m:
            v, a, n = m.groups(); out.append(["r", H(a[2:]) if a.startswith("#x") else a, int(n)])
    return out

def project(seg, c, ev=None):
    x = list(c["x"]); sp, pc, nz = c["sp"], c["pc"], c["nzcv"]; sym = []
    for name, val in WR.findall(seg):
        v = H(val[2:]) if val.startswith("#x") else None
        if v is None and ev is not None and re.fullmatch(r"v\d+", val):
            r = ev.ev(val); v = r[0] if isinstance(r, tuple) else None
        if v is None: sym.append(name); continue
        if name == "SP_EL0": sp = v
        elif name == "_PC": pc = v
        else: x[int(name[1:])] = v
    last = {}
    for m in PS.finditer(seg):
        for n in "NZCV":
            b = field(m.group(0), n)
            if b is not None: last[n] = b
    if len(last) == 4:
        if all(b.startswith("#b") for b in last.values()): nz = sum(int(last[n][2:]) << (3 - k) for k, n in enumerate("NZCV"))
        else: sym.append("PSTATE.NZCV")
    res = re.findall(r"\(write-reg \|sharedisa_res\| nil (true|false)\)", seg)
    if res not in (["true"], ["false"]):
        return {"id": c["id"], "outcome": "protocol-error"}
    def val(t):
        if t.startswith("#x"): return hex(H(t[2:]))
        r = ev.ev(t) if ev is not None else None
        return hex(r[0]) if isinstance(r, tuple) else "?"
    sysv = {r: None for r in SYSREGS}
    for name, a, b in SYSW.findall(seg): sysv[name] = val(a or b)
    el = bt = None
    for m in PS.finditer(seg):
        e, b = field(m.group(0), "EL"), field(m.group(0), "BTYPE")
        if e is not None: el = e
        if b is not None: bt = b
    def bits(t, nm):
        if t is None: return None
        if t.startswith("#b"): return int(t[2:], 2)
        sym.append("PSTATE." + nm); return "?"
    o = {"id": c["id"], "outcome": "ok" if res == ["true"] else "exception", "x": [hex(v) for v in x], "sp": hex(sp), "pc": hex(pc),
         "nzcv": nz, "mem": mem_events(seg, ev), "el": bits(el, "EL"), "btype": bits(bt, "BTYPE"), "sys": sysv}
    if any(v == "?" for v in sysv.values()): sym.append("SYSREG")
    if sym: o["symbolic"] = sorted(set(sym))
    return o

def main():
    cases = parse_cases(sys.argv[1]); work = Path(sys.argv[2]).resolve(); work.mkdir(parents=True, exist_ok=True)
    feats = R.feature_registers(IR); want = R.BASE_FEATURES
    model = work / "active.ir"; R.copy_ir_resolved(IR, model, True)
    with model.open("a") as f: f.write("\n" + program(cases, feats, want))
    drop = {f"R{i}" for i in range(31)} | {"SP_EL0", "_PC"} | {f"PSTATE.{n}" for n in "NZCV"}
    s = {k: v for k, v in default_seeds().items() if k not in drop}
    cmd = [str(BIN), "-A", str(model), "-C", str(CFG), "-T", "1", "-x", "-i", "00000000", "-e", "little",
           "--pessimistic", "--zero-memory", "--require-success", "--timeout", "600", "-f", "sharedisa_batch"]
    for k, v in s.items(): cmd += ["-R", f"{k}={v}"]
    t = time.monotonic()
    with (work / "trace.log").open("w") as o:
        r = subprocess.run(cmd, cwd=work, stdout=o, stderr=subprocess.STDOUT, env=dict(os.environ, LD_LIBRARY_PATH=Z3), timeout=900)
    el = time.monotonic() - t; model.unlink()
    raw = (work / "trace.log").read_text()
    if r.returncode != 0:
        print(json.dumps({"fatal": "isla-failed", "rc": r.returncode, "elapsed_s": round(el, 2), "tail": raw[-800:]})); sys.exit(2)
    traces = [t for t in re.split(r"(?m)^(?=\(trace\b)", raw) if t.startswith("(trace")]
    per = [[] for _ in cases]
    for t in traces:
        parts = re.split(r"\(write-reg \|sharedisa_case\| nil #x[0-9a-f]{8}\)", t)[1:]
        if len(parts) != len(cases): print(json.dumps({"fatal": "marker-count", "markers": len(parts), "cases": len(cases), "traces": len(traces)})); sys.exit(2)
        ev = bveval.Ev(bveval.defs(t))
        for k, (seg, c) in enumerate(zip(parts, cases)): per[k].append(project(seg, c, ev))
    for k, c in enumerate(cases):
        ps = per[k]; uniq = {json.dumps(p, sort_keys=True) for p in ps}
        if len(uniq) == 1: o = dict(ps[0]); o["paths"] = len(ps)
        else: o = {"id": c["id"], "outcome": "multipath", "paths": len(ps), "distinct": len(uniq), "projections": [json.loads(u) for u in sorted(uniq)]}
        print(json.dumps(o))
    print(json.dumps({"batch": len(cases), "elapsed_s": round(el, 2)}), file=sys.stderr)

if __name__ == "__main__": main()
