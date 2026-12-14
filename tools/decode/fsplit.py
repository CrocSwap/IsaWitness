#!/usr/bin/env python3
"""Split a ModelIface.Decode module into its data part (Internal/) and its private proofs (D614/D915/D925).

Internal/<X>.lean gets the module prelude (imports, opens, options, namespace) and every top-level command that
is not a theorem/lemma proved by more than `rfl`: definitions, structures, inductives, `rfl` theorems. <X>.lean
keeps the prelude, imports Internal/<X>, and holds the remaining theorems. For SimdSegments and LdstSegments,
Interface/<X>.lean gets the [F] signature class (<X>Data), and Internal/<X>.lean provides the instance.
Usage: fsplit.py <decode dir> <module path relative to it, without .lean>... (rewrites in place)"""
import re, sys
from pathlib import Path

NS = "IsaWitness.ModelIface.Decode"
BASE_IMPORTS = ["public import ArmFull", "public import IsaWitness.ModelIface.Core.Interface.Vocab"]
CMD = re.compile(r"^(?:/--|(?:@\[[^\]]*\]\s*)*(?:private |protected |public |noncomputable |partial |unsafe )*"
                 r"(?:theorem|lemma|def|abbrev|structure|inductive|instance|class|example|opaque|axiom)\b)")
THM = re.compile(r"^(?:@\[[^\]]*\]\s*)*(?:private |protected |public )*(?:theorem|lemma|example)\b")
END = re.compile(r"^(?:end\b|#print|namespace\b|open\b|set_option\b|section\b|variable\b)")
DECLKW = re.compile(r"^(?:@\[[^\]]*\]\s*)*(?:private |protected |public |noncomputable |partial |unsafe )*"
                    r"(?:theorem|lemma|def|abbrev|structure|inductive|instance|class|example|opaque|axiom)\b")

SIMD_IFACE = """/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import ArmFull
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Decode.Interface.SimdRouting

@[expose] public section

/-! Signature for the reusable SIMD segments (D542/D915: data moved to non-[F]
`Decode.Internal.SimdSegments`, instance provided by `Decode.Export`). -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode.SimdRouting
set_option autoImplicit false

namespace IsaWitness.ModelIface.Decode.SimdSegments

class SimdSegmentsData where
  catalog : List (List Route)
  blocks : {real : Type} → [Sail.SailReal real] → Int → BitVec 32 → List (List Arm)
  blocks_routes : ∀ {real : Type} [Sail.SailReal real] (pc : Int) (word : BitVec 32),
    (blocks (real := real) pc word).map (List.map Arm.route) = catalog

def catalog [d : SimdSegmentsData] : List (List Route) := d.catalog

noncomputable def blocks [d : SimdSegmentsData] {real : Type} [Sail.SailReal real]
    (pc : Int) (word : BitVec 32) : List (List Arm) :=
  d.blocks (real := real) pc word

end IsaWitness.ModelIface.Decode.SimdSegments
"""

LDST_IFACE = """/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import ArmFull
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Decode.Interface.SimdRouting
public import IsaWitness.ModelIface.Decode.Interface.LdstRouting.Defs

@[expose] public section

/-! Signature for the reusable LOAD/STORE segments (D542/D915: data moved to non-[F]
`Decode.Internal.LdstSegments`, instance provided by `Decode.Export`). -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode.SimdRouting
    IsaWitness.ModelIface.Decode.LdstRouting
set_option autoImplicit false

namespace IsaWitness.ModelIface.Decode.LdstSegments

class LdstSegmentsData where
  catalog : List (List Route)
  blocks : Int → BitVec 32 → List (List Arm)
  blocks_routes : ∀ (pc : Int) (word : BitVec 32),
    (blocks pc word).map (List.map Arm.route) = catalog

def catalog [d : LdstSegmentsData] : List (List Route) := d.catalog

noncomputable def blocks [d : LdstSegmentsData] (pc : Int) (word : BitVec 32) : List (List Arm) :=
  d.blocks pc word

end IsaWitness.ModelIface.Decode.LdstSegments
"""


def blocks(lines):
    i = 0
    while i < len(lines) and not CMD.match(lines[i]):
        i += 1
    prelude, cmds, cur, trailer = lines[:i], [], [], []
    has_decl = False
    for line in lines[i:]:
        col0 = line[:1] not in ("", " ", "\t")
        if col0 and CMD.match(line):
            if cur and not has_decl:
                cur.append(line)
            else:
                if cur: cmds.append(cur)
                cur = [line]
            has_decl = has_decl if (cur and len(cur) > 1 and not has_decl and DECLKW.match(line)) else bool(DECLKW.match(line))
            if DECLKW.match(line): has_decl = True
        elif col0 and END.match(line):
            if cur: cmds.append(cur); cur = []; has_decl = False
            trailer.append(line)
        else:
            if cur: cur.append(line)
            else: trailer.append(line)
    if cur: cmds.append(cur)
    return prelude, cmds, trailer


def is_proof(block):
    head = next((l for l in block if THM.match(l)), None)
    if head is None:
        return False
    body = " ".join(block)
    depth, cut = 0, -1
    for i, c in enumerate(body):
        if c in "([{⟨": depth += 1
        elif c in ")]}⟩": depth -= 1
        elif depth == 0 and body.startswith(":=", i):
            cut = i; break
    proof = body[cut + 2:].strip() if cut >= 0 else ""
    return proof not in ("rfl", "by rfl", "by\n  rfl") and not re.fullmatch(r"by\s+rfl", proof)


def split(root, rel, split_set):
    path = root / (rel + ".lean")
    lines = path.read_text().split("\n")
    prelude, cmds, trailer = blocks(lines)
    iface = [c for c in cmds if not is_proof(c)]
    proofs = [c for c in cmds if is_proof(c)]
    imod = f"{NS}.Internal.{rel.replace('/', '.')}"

    def data_imports(dep, seen):
        if dep in seen: return []
        seen.add(dep)
        if dep in split_set:
            return [f"{NS}.Internal.{dep.replace('/', '.')}"] if split_set[dep] else []
        if (root / "Interface" / (dep + ".lean")).exists():
            return [f"{NS}.Interface.{dep.replace('/', '.')}"]
        if not (root / (dep + ".lean")).exists():
            return []
        out = []
        for d in re.findall(r"^(?:public )?import (\S+)$", (root / (dep + ".lean")).read_text(), re.M):
            if d.startswith(NS + ".Interface.") or d.startswith(NS + ".Internal."): out.append(d)
            elif d.startswith(NS + "."): out += data_imports(d[len(NS) + 1:].replace(".", "/"), seen)
            else: out.append(d)
        return out

    def redirect(pre):
        out = []
        for l in pre:
            m = re.match(r"^((?:public )?import )(\S+)$", l)
            if m and m.group(2).startswith(NS + ".") and not m.group(2).startswith(NS + ".Interface.") and not m.group(2).startswith(NS + ".Internal."):
                dep = m.group(2)[len(NS) + 1:].replace(".", "/")
                for d in data_imports(dep, set()):
                    line = f"{m.group(1)}{d}"
                    if line not in out: out.append(line)
                continue
            out.append(l)
        return out

    ipre = redirect(prelude)
    k = next(i for i, l in enumerate(ipre) if l.startswith("module"))
    for base in BASE_IMPORTS[::-1]:
        if base not in ipre: ipre.insert(k + 1, base)
    ppre = list(prelude)
    flat = lambda cs: [l for c in cs for l in c]
    ipath = root / "Internal" / (rel + ".lean")
    if not iface:
        return 0, len(proofs), None

    if rel in ("SimdSegments", "LdstSegments"):
        sig_path = root / "Interface" / (rel + ".lean")
        sig_path.parent.mkdir(parents=True, exist_ok=True)
        sig_path.write_text(SIMD_IFACE if rel == "SimdSegments" else LDST_IFACE)
        ipre.insert(k + 1, f"public import {NS}.Interface.{rel}")
        body_lines = []
        for l in flat(iface):
            l = re.sub(r"^def catalog\b", "def catalogData", l)
            l = re.sub(r"^noncomputable def blocks\b", "noncomputable def blocksData", l)
            l = re.sub(r"^theorem blocks_routes\b", "theorem blocksData_routes", l)
            l = l.replace("(blocks ", "(blocksData ").replace("= catalog :=", "= catalogData :=")
            body_lines.append(l)
        if rel == "SimdSegments":
            body_lines += [
                "noncomputable instance instSimdSegmentsData : SimdSegmentsData where",
                "  catalog := catalogData",
                "  blocks := @blocksData",
                "  blocks_routes := @blocksData_routes",
                "",
                "theorem blocks_routes {real : Type} [Sail.SailReal real] (pc : Int) (word : BitVec 32) :",
                "    (blocks (real := real) pc word).map (List.map Arm.route) = catalog := by",
                "  rfl",
                "",
            ]
        else:
            body_lines += [
                "noncomputable instance instLdstSegmentsData : LdstSegmentsData where",
                "  catalog := catalogData",
                "  blocks := blocksData",
                "  blocks_routes := blocksData_routes",
                "",
                "theorem blocks_routes (pc : Int) (word : BitVec 32) :",
                "    (blocks pc word).map (List.map Arm.route) = catalog := by",
                "  rfl",
                "",
            ]
        ipath.parent.mkdir(parents=True, exist_ok=True)
        ipath.write_text("\n".join(ipre + body_lines + trailer).rstrip("\n") + "\n")
        cls_name = "SimdSegmentsData" if rel == "SimdSegments" else "LdstSegmentsData"
        inst_name = "instSimdSegmentsData" if rel == "SimdSegments" else "instLdstSegmentsData"
        proof_lines = []
        for l in flat(proofs):
            l = l.replace("blocks, List.map_cons", f"blocks, {cls_name}.blocks, {inst_name}, blocksData, List.map_cons")
            proof_lines.append(l)
        kp = next(i for i, l in enumerate(ppre) if l.startswith("module"))
        ppre.insert(kp + 1, f"public import {imod}")
        path.write_text("\n".join(ppre + proof_lines + trailer).rstrip("\n") + "\n")
        return len(iface), len(proofs), None

    if not proofs:
        ipath.parent.mkdir(parents=True, exist_ok=True)
        ipath.write_text("\n".join(ipre + flat(iface) + trailer).rstrip("\n") + "\n")
        path.unlink()
        return len(iface), 0, rel
    kp = next(i for i, l in enumerate(ppre) if l.startswith("module"))
    ppre.insert(kp + 1, f"public import {imod}")
    ipath.parent.mkdir(parents=True, exist_ok=True)
    ipath.write_text("\n".join(ipre + flat(iface) + trailer).rstrip("\n") + "\n")
    path.write_text("\n".join(ppre + flat(proofs) + trailer).rstrip("\n") + "\n")
    return len(iface), len(proofs), None


def redirect_moved(root, moved):
    for f in root.rglob("*.lean"):
        t = f.read_text(); n = t
        for rel in moved:
            old = f"{NS}.{rel.replace('/', '.')}"
            n = re.sub(rf"^((?:public )?import ){re.escape(old)}$", rf"\g<1>{NS}.Internal.{rel.replace('/', '.')}", n, flags=re.M)
        if n != t: f.write_text(n)


if __name__ == "__main__":
    root = Path(sys.argv[1]); rels = sys.argv[2:]
    moved = []
    split_set = {}
    for rel in rels:
        _, cmds, _ = blocks((root / (rel + ".lean")).read_text().split("\n"))
        split_set[rel] = any(not is_proof(c) for c in cmds)
    for rel in rels:
        i, p, m = split(root, rel, split_set)
        if m: moved.append(m)
        print(f"{rel}: {i} to Internal, {p} proofs kept" + (" (moved whole)" if m else ""))
    redirect_moved(root, moved)
