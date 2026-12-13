#!/usr/bin/env python3
# Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.

"""Whole-decoder route rows (D776, S7c): for each of the ten top-level __DecodeA64 groups, the ordered
(see, guard) rows of every segment, parsed with the SIMD/LoadStore route grammar plus full-word equality
atoms. Guards only: the fall-through theorem needs the routes, not the arm actions.

Usage: gen_all_routes.py [--tsv OUT]   (run from tools/decode). Exits 1 if any group fails to parse."""
from argparse import ArgumentParser
import re
import sys

from decode_paths import MODEL
import gen_simd_routes as simd
import gen_ldst_routes as ldst

FULL = re.compile(r"\(__opcode (==|!=) (0b[01]{32}|0[xX][\da-fA-F]+)#32\)")
TOP = ["Reserved", "SME", "Unallocated1", "SVE", "Unallocated2", "DataProcImm", "BranchExcSys", "LoadStore",
       "DataProcReg", "DataProcFPSIMD"]


def guard(source):
    """ldst grammar (==, != slices and bits) after rewriting full-word tests as 32-bit slices."""
    source = FULL.sub(lambda m: f"((Sail.BitVec.castWidth (m := 32) (Sail.BitVec.extractLsb __opcode 31 0)) "
                                f"{m.group(1)} ({m.group(2)}#32 : (BitVec 32)))", source)
    return ldst.guard_ast(source)


def rows(path, name, terminal):
    body = ldst.flatten_nested(simd.segment_body(path, name))
    pattern = re.compile(simd.START_ARM + r"(.*?)\) else") if terminal else simd.ARM
    matched = list(pattern.finditer(body))
    registers = [int(k) for k in re.findall(r"writeReg SEE (-?\d+)", body)]
    assert registers == [int(m.group(4)) for m in matched], (name, len(registers), len(matched))
    return [(int(m.group(4)), guard(m.group(2))) for m in matched]


def model_defs():
    defs = {}
    for path in MODEL.parent.glob("M*.lean"):
        for name in re.findall(r"^(?:noncomputable )?def (__DecodeA64_\w+) ", path.read_text(), re.M):
            defs[name] = path
    return defs


def groups():
    """{group: [(segment index or None, model name, terminal, rows)]}, in top-level order."""
    defs, out, fails = model_defs(), {}, []
    for g in TOP:
        segs = sorted(int(n.rsplit("__seg", 1)[1]) for n in defs if n.startswith(f"__DecodeA64_{g}__seg"))
        parts = [(k, f"__DecodeA64_{g}__seg{k}", k == segs[-1]) for k in segs] or [(None, f"__DecodeA64_{g}", True)]
        out[g] = []
        for k, name, terminal in parts:
            try:
                out[g].append((k, name, terminal, rows(defs[name], name, terminal)))
            except Exception as e:  # report every failure in one pass
                fails.append(f"{name}: {type(e).__name__}: {str(e)[:300]}")
    return out, fails


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--tsv")
    args = parser.parse_args()
    out, fails = groups()
    total = 0
    lines = []
    for g, parts in out.items():
        n = sum(len(r) for *_, r in parts)
        total += n
        print(f"{g}: {len(parts)} segment(s), {n} rows")
        for k, name, terminal, rs in parts:
            lines += [f"{g}\t{'' if k is None else k}\t{int(terminal)}\t{see}\t{gd}" for see, gd in rs]
    print(f"total rows: {total}; failures: {len(fails)}")
    for f in fails:
        print("  FAIL", f)
    if args.tsv:
        open(args.tsv, "w").write("group\tsegment\tterminal\tsee\tguard\n" + "\n".join(lines) + "\n")
    sys.exit(1 if fails else 0)


if __name__ == "__main__":
    main()
