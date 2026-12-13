#!/usr/bin/env python3
"""Build-cost post-pass for the generated model (rewrite D542/D553, owner modsys). Runs last.

Measured on GB10 (model.md section 1): the cold model build drops from 2,590 to about 1,300 core-s, and the
critical path from about 155 s to about 60-70 s. No model behaviour changes; every definition keeps its body.

L1  Every generated function is `noncomputable def`, and so is `ArmFull.initialState`. Nothing executes the
    model, and code generation was most of the cost of the large functions (M0210: 41 s -> 5 s).
    EXCEPT parameterless constants with a literal value (`def UART_BASE := 0x3C00#16`), which stay
    computable: computable signed definitions use them.
L2  No `Repr` instances in ArmFull.Defs or the Sail runtime, and no ExposedRepr/ExposedHashable meta-imports.
    One is KEPT: `BarrierExt` derives `Repr` (built in), because `sail_barrier_ext` logs `reprStr b` into
    the event trace.
L3  The runtime no longer imports `Lean`. The `match_bv`/`bvpat` syntax in Sail/BitVec, which the model never
    uses, is removed, and so is the `simp_sail` simp set (Sail/Attr) with its attributes.
L5  ArmFull/Defs.lean is split into parallel parts under ArmFull/DefsP/:
      T0_k  dependency-free declarations, balanced over NT0 modules;
      T1    the remaining declarations and namespace Regs;
      G_j   namespace Register, in NREG chunks;
    with ArmFull/Defs.lean kept as the umbrella that holds the tail. The environment is unchanged: same
    constants, same types, modulo hygienic universe names in auto-generated enum noConfusion.

Deterministic: the output depends only on the input tree. Run on the post tree after
packed_module_postpass.py and expose_syntax_postpass.py.
"""
import argparse
import hashlib
import json
import os
import re
from pathlib import Path

# L1 exemption: a parameterless constant whose value is a literal stays computable, because computable
# signed definitions use such constants (Arch's isMMIO uses UART_BASE and GIC_BASE; D553 defect, 04:10Z).
LITERAL_CONST = r"[A-Za-z_][\w']*(?: : [^:=\n]+)? := (?:\d+|0[xb][0-9A-Fa-f_]+#\d+|true|false)$"

NT0, NREG = 4, 4


def rd(p):
    return p.read_text()


def wr(p, s):
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(s)


def once(s, old, new, what):
    if s.count(old) != 1:
        raise ValueError(f"unexpected layout ({what}): {old[:60]!r}")
    return s.replace(old, new, 1)


# ---------------- L3: runtime without Lean ----------------
def l3_bitvec(s):
    i = s.index("abbrev dite_gather")
    j = s.index("meta section open Lean Elab Term")
    body = s[i:j].rstrip() + "\n"
    if "match_bv" in body or "Lean." in body:
        raise ValueError("BitVec: dite_gather block references Lean")
    hdr = s[:s.index("-/") + 2] if s.startswith("module /-") else "module"
    hdr = hdr.replace("module /-", "module\n/-", 1)
    return (hdr + "\n-- perf postpass L3: the match_bv/bvpat syntax (meta, needs Lean) is removed; the model\n"
            "-- never uses it.\n@[expose] public section\nopen BitVec\n\n" + body + "\nend\n")


def strip_attr(s, attr):
    s = re.sub(r"^@\[" + attr + r"\]\s*\n", "", s, flags=re.M)
    s = re.sub(r"@\[" + attr + r"\]\s*", "", s)
    s = s.replace(f"@[simp, {attr}]", "@[simp]").replace(f"@[{attr}, simp]", "@[simp]")
    return s


def strip_repr(s, keep=()):
    s = s.replace(" public meta import ArmCert.BuildTools.ExposedRepr", "")
    s = s.replace(" public meta import ArmCert.BuildTools.ExposedHashable", "")
    out = []
    lines = s.split("\n")
    cur = None
    for line in lines:
        m = re.match(r"^(inductive|structure)\s+(\S+)", line)
        if m:
            cur = m.group(2)
        if cur in keep:
            out.append(line)
            continue
        if re.match(r"^\s*deriving Repr\s*$", line):
            continue
        line = re.sub(r"(deriving[^\n]*?), Repr\b", r"\1", line)
        line = re.sub(r"(deriving\s+)Repr, ", r"\1", line)
        out.append(line)
    return "\n".join(out)


# ---------------- L5: Defs split ----------------
KW = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:noncomputable )?(inductive|structure|def|abbrev|instance|class|theorem|"
                r"deriving instance|attribute)\b")
NM = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:noncomputable )?(?:inductive|structure|def|abbrev|class)\s+([A-Za-z_][\w.']*)")
IDRE = re.compile(r"[A-Za-z_][\w']*")


def split_defs(src):
    lines = src.split("\n")
    first = lines[0]
    if not first.startswith("module public import Sail "):
        raise ValueError("Defs header")
    rest_first = first[len("module public import Sail"):]
    ivar = next(i for i, l in enumerate(lines) if l.startswith("variable {real : Type}"))
    hdr = lines[1:ivar + 1]
    i_regs, i_regs_end = lines.index("namespace Regs"), lines.index("end Regs")
    i_reg, i_reg_end = lines.index("namespace Register"), lines.index("end Register")
    T = lines[ivar + 1:i_regs]
    REGS = lines[i_regs:i_regs_end + 1]
    REG = lines[i_reg + 1:i_reg_end]
    TAIL = lines[i_reg_end + 1:]
    blocks, pend_doc = [], False
    for l in T:
        if l.startswith("/--"):
            blocks.append([l]); pend_doc = True; continue
        if KW.match(l):
            if pend_doc:
                blocks[-1].append(l); pend_doc = False
            else:
                blocks.append([l])
        elif not blocks:
            blocks.append([l])
        else:
            blocks[-1].append(l)
    info, names = [], {}
    for b in blocks:
        hl = next((l for l in b if KW.match(l)), b[0])
        m = NM.match(hl)
        n = m.group(1) if m else None
        ctors = (re.findall(r"^\s*\|\s*([A-Za-z_][\w']*)", "\n".join(b), flags=re.M)
                 if hl.lstrip("@[]").startswith("inductive") else [])
        info.append({"n": n, "b": b, "ctors": ctors})
        if n:
            names[n] = len(info) - 1
    owner = {}
    for i, x in enumerate(info):
        for c in x["ctors"]:
            owner.setdefault(c, i)
    for i, x in enumerate(info):
        txt = "\n".join(x["b"])
        if x["n"]:
            txt = txt.replace(x["n"], "", 1)
        deps = set()
        for t in set(IDRE.findall(txt)):
            if t in names and names[t] != i:
                deps.add(names[t])
            elif t in owner and owner[t] != i:
                deps.add(owner[t])
        x["deps"] = deps
    lv = {}
    order = list(range(len(info)))
    for i in order:  # declarations only reference earlier ones
        lv[i] = 1 + max([lv[j] for j in info[i]["deps"] if j in lv], default=-1)
    lvl0 = [i for i in order if lv[i] == 0 and info[i]["n"]]
    s0 = set(lvl0)
    other = [i for i in order if i not in s0]
    cost = lambda i: len(info[i]["b"]) + 3 * len(info[i]["ctors"])
    bins, load = [[] for _ in range(NT0)], [0] * NT0
    for i in sorted(lvl0, key=lambda i: (-cost(i), i)):
        k = load.index(min(load)); bins[k].append(i); load[k] += cost(i)

    def opens_of(idx):
        o = []
        for i in idx:
            for l in info[i]["b"]:
                m = re.match(r"^\s*open\s+(\S+)\s*$", l)
                if m:
                    o.append(m.group(1))
        return o

    def mod(imports, opens, body):
        return ("\n".join(["module " + "\n".join("public import " + m for m in imports) + rest_first] + hdr
                          + (["open " + " ".join(opens)] if opens else []) + body) + "\n")

    files = {}
    t0 = []
    for k, bn in enumerate(bins):
        bn.sort()
        files[f"ArmFull/DefsP/T0_{k}.lean"] = mod(["Sail"], [], [l for i in bn for l in info[i]["b"]])
        t0.append(f"ArmFull.DefsP.T0_{k}")
    op0 = opens_of(lvl0)
    files["ArmFull/DefsP/T1.lean"] = mod(t0, op0, [l for i in other for l in info[i]["b"]] + REGS)
    op_all = op0 + opens_of(other)
    starts = [i for i, l in enumerate(REG) if re.match(r"^(@\[reducible\] )?def ", l)
              and not (i > 0 and REG[i - 1].rstrip().endswith("-/"))]
    cuts = [starts[int(len(starts) * j / NREG)] for j in range(NREG)] + [len(REG)]
    gs = []
    for j in range(NREG):
        files[f"ArmFull/DefsP/G_{j}.lean"] = mod(["ArmFull.DefsP.T1"], op_all,
                                                 ["namespace Register"] + REG[cuts[j]:cuts[j + 1]] + ["end Register"])
        gs.append(f"ArmFull.DefsP.G_{j}")
    files["ArmFull/Defs.lean"] = mod(gs, op_all, TAIL)
    return files


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("root", type=Path)
    ap.add_argument("--manifest", type=Path, required=True)
    a = ap.parse_args()
    r = a.root
    changed = {}

    def put(rel, new):
        p = r / rel
        old = p.read_text() if p.exists() else None
        if old != new:
            wr(p, new); changed[rel] = hashlib.sha256(new.encode()).hexdigest()

    # L3
    put("Sail/BitVec.lean", l3_bitvec(rd(r / "Sail/BitVec.lean")))
    put("Sail/Attr.lean", "module\n-- perf postpass L3: the simp_sail simp set is removed (unused); no Lean import.\n")
    for p in sorted((r / "Sail").glob("*.lean")):
        rel = p.relative_to(r).as_posix()
        if rel in ("Sail/Attr.lean", "Sail/BitVec.lean"):
            continue
        s = strip_attr(rd(p), "simp_sail")
        if rel in ("Sail/Common.lean", "Sail/ConcurrencyInterfaceV1.lean"):
            s = strip_repr(s)
        put(rel, s)
    put("ArmFull/SpecializationV1.lean", strip_attr(rd(r / "ArmFull/SpecializationV1.lean"), "simp_sail"))
    # L2 + Defs Repr exception
    defs = strip_repr(rd(r / "ArmFull/Defs.lean"), keep=("BarrierExt",))
    if defs.count("inductive BarrierExt where\n  | Barrier_CSDB (_ : Unit)\n  deriving Inhabited, BEq, Repr\n") != 1:
        raise ValueError("BarrierExt must keep its Repr (sail_barrier_ext logs reprStr)")
    # L5
    for rel, s in split_defs(defs).items():
        put(rel, s)
    # L1
    for p in sorted((r / "ArmFull/Fn").glob("*.lean")):
        put(p.relative_to(r).as_posix(), re.sub(r"^def (?!" + LITERAL_CONST + ")", "noncomputable def ", rd(p),
                                                flags=re.M))
    put("ArmFull.lean", once(rd(r / "ArmFull.lean"), "\ndef initialState ", "\nnoncomputable def initialState ",
                             "initialState"))
    for p in sorted(r.rglob("*.lean")):
        s = rd(p)
        if re.search(r"\bsimp_sail\b", s) and p.relative_to(r).as_posix() != "Sail/Attr.lean":
            raise ValueError("simp_sail left in " + str(p))
    a.manifest.parent.mkdir(parents=True, exist_ok=True)
    a.manifest.write_text(json.dumps({"pass": "perf_postpass", "changed": len(changed),
                                      "files": dict(sorted(changed.items()))}, indent=2) + "\n")


if __name__ == "__main__":
    main()
