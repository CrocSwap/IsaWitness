#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Crocodile Labs Inc.
# SPDX-License-Identifier: Apache-2.0
"""Fixed bits of each decode function's parameters (input to tools/census/ParamCheck.lean).

The model's dispatcher calls `decode_X f1 ... fn` with `let fi := BitVec.slice __opcode lo w` just before the call,
under the guard that the word matches form X's pattern (`Form.mask` / `Form.value` in IsaWitness/Std/Inventory.lean).
So parameter i of decode_X has the bits `(mask >> lo) & (2^w - 1)` fixed to `(value >> lo) & (2^w - 1)`.
Output census/decode-field-masks.tsv: decode, index, lo, width, fmask, fval. Run from stdlib/.
"""
import re
from pathlib import Path

INV = Path("IsaWitness/Std/Inventory.lean").read_text()
FN = Path(".model/ArmFull/Fn")
OUT = Path("census/decode-field-masks.tsv")
OUT_RESERVED = Path("census/decode-reserved.tsv")


def table(fn_name):
    """Form constructor -> value of `def Form.<fn_name>` match arms."""
    start = INV.index(f"def Form.{fn_name} ")
    end = INV.index("\ndef ", start + 1)
    out = {}
    for m in re.finditer(r"\| \.«([^»]+)» => 0x([0-9A-Fa-f]+)#32", INV[start:end]):
        out[m.group(1)] = int(m.group(2), 16)
    return out


mask, value = table("mask"), table("value")


def reserved_table():
    """Form constructor -> list of reserved cubes (mask, value): words of the pattern that decode to another form."""
    start = INV.index("def Form.reserved ")
    end = INV.index("\ndef ", start + 1)
    out = {}
    for m in re.finditer(r"\| \.«([^»]+)» => \[([^\]]*)\]", INV[start:end]):
        cubes = re.findall(r"\(0x([0-9A-Fa-f]+)#32, 0x([0-9A-Fa-f]+)#32\)", m.group(2))
        out[m.group(1)] = [(int(a, 16), int(b, 16)) for a, b in cubes]
    return out


reserved = reserved_table()
res_rows = []
rows = []
seen = set()
let_re = re.compile(r"let (\w+) := \(BitVec\.slice __opcode (\d+) (\d+)\)")
call_re = re.compile(r"\(decode_(\w+)((?: \w+)*)\)")
for f in sorted(FN.glob("*.lean")):
    text = " ".join(f.read_text().split())
    if "__opcode" not in text:
        continue
    for m in call_re.finditer(text):
        form = m.group(1)
        if form not in mask or form in seen:
            continue
        args = m.group(2).split()
        # the lets of this clause: the slices just before the call
        window = text[max(0, m.start() - 3000):m.start()]
        slices = {}
        for lm in let_re.finditer(window):
            slices[lm.group(1)] = (int(lm.group(2)), int(lm.group(3)))
        if not all(a in slices for a in args):
            continue
        seen.add(form)
        for i, a in enumerate(args):
            lo, w = slices[a]
            fm = (mask[form] >> lo) & ((1 << w) - 1)
            fv = (value[form] >> lo) & ((1 << w) - 1)
            rows.append(f"decode_{form}\t{i}\t{lo}\t{w}\t{fm}\t{fv}")
        # a reserved cube, as per-field (mask, value); bits outside every field are fixed by the pattern
        for k, (cm, cv) in enumerate(reserved.get(form, [])):
            for i, a in enumerate(args):
                lo, w = slices[a]
                fm = (cm >> lo) & ((1 << w) - 1)
                if fm:
                    res_rows.append(f"decode_{form}\t{k}\t{i}\t{w}\t{fm}\t{(cv >> lo) & ((1 << w) - 1)}")
OUT.write_text("decode\tindex\tlo\twidth\tfmask\tfval\n" + "\n".join(rows) + "\n")
OUT_RESERVED.write_text("decode\tcube\tindex\twidth\tfmask\tfval\n" + "\n".join(res_rows) + "\n")
print(f"{len(res_rows)} reserved-cube field rows")
print(f"{len(seen)} forms, {len(rows)} fields; forms without a parsed call: {len(set(mask) - seen)}")
