#!/usr/bin/env python3
"""NonInventory and Base's row table come from one inventory (l4-fidelity): compare every field of
IsaWitness/Base/Interface/Form.lean's Form.rowOf arms with the scratch gen_inventory output (the per-field tables
of Std/Base/Inventory/Defs.lean): name, mask, value, seeIndex, seeFloor, reserved, witness, and the form set and
order. Exit 1 on any difference. Usage: check_rows.py FORM_LEAN GEN_DEFS_LEAN"""
import re, sys
FIELDS = ["name", "mask", "value", "seeIndex", "seeFloor", "reserved", "witness"]
# Lean string gaps ("abc\\<newline><indent>def" == "abcdef") are joined before comparing.
norm = lambda s: " ".join(re.sub(r"\\\n\s*", "", s).split())


def split_top(s):
    out, depth, cur = [], 0, ""
    for ch in s:
        if ch in "([⟨{": depth += 1
        if ch in ")]⟩}": depth -= 1
        if ch == "," and depth == 0:
            out.append(cur.strip()); cur = ""
        else:
            cur += ch
    out.append(cur.strip())
    return out


def arms(text):
    return [(m.group(1).strip('«»'), norm(m.group(2))) for m in
            re.finditer(r"^  \| \.?(«[^»]+»|\w+)\s*=>(.*?)(?=^  \| |^\S|\Z)", text, re.M | re.S)]


form_src, gen_src = (open(p).read() for p in sys.argv[1:3])
body = form_src[form_src.index("def Form.rowOf : Form → FormRow"):]
nl = body.index("\n") + 1
end = re.search(r"^\S", body[nl:], re.M)
body = body[:nl + end.start()] if end else body
rows = {}
order = []
for ctor, rhs in arms(body):
    inner = rhs.strip()
    assert inner.startswith("⟨") and inner.endswith("⟩"), (ctor, inner[:60])
    vals = split_top(inner[1:-1])
    assert len(vals) == len(FIELDS), (ctor, len(vals))
    rows[ctor] = dict(zip(FIELDS, vals)); order.append(ctor)
bad = 0
for f in FIELDS:
    m = re.search(rf"^def Form\.{f} : Form → .*?$(.*?)(?=^\S|\Z)", gen_src, re.M | re.S)
    assert m, f
    gen = arms(m.group(1))
    if [c for c, _ in gen] != order:
        print(f"check_rows: {f}: form set/order differs ({len(gen)} generated vs {len(order)} rows)"); bad += 1; continue
    for c, v in gen:
        if norm(v) != norm(rows[c][f]):
            bad += 1
            if bad <= 5: print(f"check_rows: {c}.{f}: Form.lean {rows[c][f][:60]!r} vs generated {v[:60]!r}")
print(f"check_rows: {len(order)} forms x {len(FIELDS)} fields, {bad} differences")
sys.exit(1 if bad else 0)
