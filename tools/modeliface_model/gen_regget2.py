#!/usr/bin/env python3
"""Generate IsaWitness/ModelIface/Core/Interface/RegGet2.lean (D745/D751, C9 for Forms).

Input: tools/modeliface_model/regget2-names.tsv (ct-1 c9-names-needed: `Model.<name>\t<uses>`). For every
`Model.Register.<X>` (or `<X>_set`) it reads the register definition in the vendored model
(model/ArmFull/DefsP/*.lean) and emits `<X>_get` / `<X>_set` equations onto the register-bank field
(`Regs.ref_<B> .X`) or the struct field (`where get r := r.F`), each by `rfl` (C7). For every
`Model.Regs.ref_<B>` it emits `ref_<B>_get` / `ref_<B>_set`; names in MISC get their rfl unfolding
equation. Other names (e.g. RegMap.set_set_same, not rfl, C7) are reported, not emitted.
Usage: python3 tools/modeliface_model/gen_regget2.py <repo>   (RW_GEN_OUT redirects the output root)
"""
import os, re, sys
from pathlib import Path

repo = Path(sys.argv[1])
rows = [l.split("\t")[0].strip() for l in (repo / "tools/modeliface_model/regget2-names.tsv").read_text().split("\n")
        if l.strip() and not l.startswith("#")]
src = "\n".join(p.read_text() for p in sorted((repo / "model/ArmFull/DefsP").glob("*.lean")))
BANK = re.compile(r"def (\S+) : Sail\.ConcurrencyInterfaceV1\.RegisterRef Regs (.+?) := Regs\.ref_(\w+) \.(\S+)\s*$", re.M)
FIELD = re.compile(r"^def (\S+) : Sail\.ConcurrencyInterfaceV1\.RegisterRef Regs (.+?) where\n  get r := r\.(\S+)\n"
                   r"  set v r := \{ r with (\S+) := v \}", re.M)
REFTY = re.compile(r"^def ref_(\w+) \(k : Bank_\w+\) : Sail\.ConcurrencyInterfaceV1\.RegisterRef Regs (.+?) where", re.M)
bank = {m.group(1): (m.group(2), m.group(3)) for m in BANK.finditer(src)}
field = {m.group(1): (m.group(2), m.group(3)) for m in FIELD.finditer(src)}
refty = {m.group(1): m.group(2) for m in REFTY.finditer(src)}


# Non-register names: rfl unfolding equations, statement = the model definition body (copied from
# model/sources/runtime-raw and model/ArmFull/Fn), keyed by the c9-names entry they replace.
MISC = {
    'Model.BitVec.extractLsb': 'theorem BitVec_extractLsb_def {w : Nat} (x : BitVec w) (hi lo : Nat) :\n    Sail.BitVec.extractLsb x hi lo = x.extractLsb hi lo := rfl',
    'Model.BitVec.length': 'theorem BitVec_length_def {w : Nat} (x : BitVec w) : Sail.BitVec.length x = w := rfl',
    'Model.IsZero': 'theorem IsZero_def {k_n : Nat} (x : BitVec k_n) :\n    ArmFull.Functions.IsZero x =\n      (x == Sail.BitVec.castWidth (BitVec.zero (Sail.BitVec.length x))) := rfl',
    'Model.RegMap.set': "theorem RegMap_set_def {κ α : Type} [DecidableEq κ] (f : RegMap κ α) (k : κ) (v : α) :\n    RegMap.set f k v = fun k' => if k' = k then v else f k' := rfl",
    'Model.SailReal.zero': 'theorem SailReal_zero_def {R : Type} [Sail.SailReal R] :\n    (Sail.SailReal.zero : R) = Sail.SailReal.ofInt 0 := rfl',
    'Model.SailReal.one': 'theorem SailReal_one_def {R : Type} [Sail.SailReal R] :\n    (Sail.SailReal.one : R) = Sail.SailReal.ofInt 1 := rfl',
    'Model.SailReal.sub': 'theorem SailReal_sub_def {R : Type} [Sail.SailReal R] (x y : R) :\n    Sail.SailReal.sub x y = Sail.SailReal.add x (Sail.SailReal.neg y) := rfl',
    'Model.SailReal.abs': 'theorem SailReal_abs_def {R : Type} [Sail.SailReal R] (x : R) :\n    Sail.SailReal.abs x =\n      (if Sail.SailReal.lt x Sail.SailReal.zero then Sail.SailReal.neg x else x) := rfl',
    'Model.PreSail.chooseAt': 'set_option autoImplicit true in\ntheorem PreSail_chooseAt_def [Arch] {Regs : Type} (p : Sail.Primitive) (ℓ : ChoiceLabel) :\n    (PreSail.chooseAt p ℓ : PreSailM Regs c ue p.reflect) =\n      (do pure (c.chooseAt p ℓ (← get).choiceState)) := rfl',
    'Model.PreSail.undefined_range_at': 'set_option autoImplicit true in\ntheorem PreSail_undefined_range_at_def [Arch] {Regs : Type} (ℓ : ChoiceLabel) (low high : Int) :\n    (PreSail.undefined_range_at ℓ low high : PreSailM Regs c ue Int) =\n      (if low ≤ high then do\n        let i ← PreSail.chooseAt (.fin (high - low).toNat) ℓ\n        pure (low + i.val)\n      else throw .Unreachable) := rfl',
}


def thm(head, lhs, rhs):
    one = f"theorem {head} : {lhs} = {rhs} := rfl"
    if len(one) <= 100:
        return one
    two = f"theorem {head} :\n    {lhs} = {rhs} := rfl"
    if max(map(len, two.split("\n"))) <= 100:
        return two
    return f"theorem {head} :\n    {lhs} =\n      {rhs} := rfl"


out, regs, refs, skipped, misc = [], [], [], [], []
for n in rows:
    if n.startswith("Model.Register."):
        x = n[len("Model.Register."):]
        if x.endswith("_set") and x[:-4] in (field.keys() | bank.keys()):
            x = x[:-4]
        if x not in regs:
            regs.append(x)
    elif n.startswith("Model.Regs.ref_"):
        refs.append(n[len("Model.Regs.ref_"):])
    elif n in MISC:
        misc.append(MISC[n])
    else:
        skipped.append(n)
for x in regs:
    if x in bank:
        ty, b = bank[x]
        out.append(thm(f"{x}_get (r : Regs)", f"Register.{x}.get r", f"r.bank_{b} .{x}"))
        out.append(thm(f"{x}_set (v : {ty}) (r : Regs)", f"Register.{x}.set v r",
                       f"{{ r with bank_{b} := RegMap.set r.bank_{b} .{x} v }}"))
    elif x in field:
        ty, f = field[x]
        out.append(thm(f"{x}_get (r : Regs)", f"Register.{x}.get r", f"r.{f}"))
        out.append(thm(f"{x}_set (v : {ty}) (r : Regs)", f"Register.{x}.set v r", f"{{ r with {f} := v }}"))
    else:
        skipped.append("Model.Register." + x)
for b in refs:
    if b not in refty:
        skipped.append("Model.Regs.ref_" + b)
        continue
    out.append(thm(f"ref_{b}_get (k : Bank_{b}) (r : Regs)", f"(Regs.ref_{b} k).get r", f"r.bank_{b} k"))
    out.append(thm(f"ref_{b}_set (k : Bank_{b}) (v : {refty[b]}) (r : Regs)", f"(Regs.ref_{b} k).set v r",
                   f"{{ r with bank_{b} := RegMap.set r.bank_{b} k v }}"))
out += misc
text = """module
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Core.Interface.Roots
@[expose] public section
/-!
# IsaWitness.ModelIface.Core.Interface.RegGet2 ([F], C9 for Forms, D745/D751)

GENERATED by `tools/modeliface_model/gen_regget2.py` from `regget2-names.tsv`. More register getter
and setter equations in the `RegGet` style (new-version module beside the landed `RegGet`, same
namespace), plus the bank-reference equations and rfl unfolding equations of the other model
names Forms simps with, so Forms rewrites with these names instead of
unfolding model getters (C9). All hold by `rfl` (C7).
-/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull IsaWitness.Std
set_option autoImplicit false

namespace IsaWitness.ModelIface.RegGet

""" + "\n".join(out) + "\n\nend IsaWitness.ModelIface.RegGet\n"
o = Path(os.environ.get("RW_GEN_OUT") or repo) / "IsaWitness/ModelIface/Core/Interface/RegGet2.lean"
o.parent.mkdir(parents=True, exist_ok=True)
o.write_text(text)
print(f"RegGet2: {len(regs)} registers, {len(refs)} refs, {len(misc)} misc, {len(out)} theorems; not emitted: {skipped}")
