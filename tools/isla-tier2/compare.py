#!/usr/bin/env python3
"""R3b comparator: Lean vs Isla observations, per case id.
Both outcomes (ok and exception) are compared on the same fields: x0..x30, sp, pc, nzcv, memory events
(in order), PSTATE.EL, PSTATE.BTYPE, and the exception-state registers ESR/ELR/FAR/SPSR_EL1..3:
a register Isla wrote must equal Lean's final value; a register Isla did not write must be unchanged in Lean.
Unchecked per field: the Lean exception kind (Isla's batch transport catches every Sail exception into one
result bit, so the kind is recorded on the Lean side only).
Classes: match | exception-match | mismatch:outcome | mismatch:value | partial:{symbolic,multipath,isla-timeout,
isla-failed,protocol-error} | missing. C29 (all-choices) results for partial cases come from c29.py / c29mp.py.
Usage: compare.py LEAN.jsonl ISLA.jsonl [OUT.json]"""
import json, sys, collections
def load(p):
    out = {}
    for l in open(p):
        if l.startswith("{"):
            d = json.loads(l)
            if "id" in d: out[d["id"]] = d
    return out
def diffs(l, i):
    d = [f"x{r}" for r in range(31) if l["x"][r] != i["x"][r]]
    d += [f for f in ("sp", "pc", "nzcv", "mem", "el", "btype") if l.get(f) != i.get(f)]
    for reg, iv in i["sys"].items():
        lv, changed = l["sys"][reg]
        if iv is None:
            if changed: d.append(reg + "(lean-only-write)")
        elif iv == "?" or int(iv, 16) != int(lv, 16): d.append(reg)
    return d
if __name__ == "__main__":
    L, I = load(sys.argv[1]), load(sys.argv[2])
    rows = []; c = collections.Counter()
    for k in sorted(set(L) | set(I), key=lambda s: (int(s.split(".")[0]), s)):
        l, i = L.get(k), I.get(k)
        if l is None or i is None: cls, why = "missing", "lean" if l is None else "isla"
        elif i["outcome"] in ("multipath", "isla-timeout", "isla-failed", "protocol-error"):
            cls, why = "partial:" + i["outcome"], str(i.get("distinct", i.get("why", "")))
        elif l["outcome"] != i["outcome"]: cls, why = "mismatch:outcome", f"lean={l['outcome']} isla={i['outcome']}"
        elif i.get("symbolic"): cls, why = "partial:symbolic", ",".join(i["symbolic"])
        else:
            d = diffs(l, i)
            ok = "match" if l["outcome"] == "ok" else "exception-match"
            cls, why = ("mismatch:value", ",".join(d)) if d else (ok, l.get("kind", ""))
        c[cls] += 1; rows.append({"id": k, "class": cls, "why": why})
    print(json.dumps(dict(c)))
    for r in rows:
        if r["class"] not in ("match", "exception-match"): print(r["id"], r["class"], r["why"])
    if len(sys.argv) > 3: json.dump({"counts": dict(c), "rows": rows}, open(sys.argv[3], "w"), indent=0)
