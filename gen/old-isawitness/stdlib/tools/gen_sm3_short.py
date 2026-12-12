#!/usr/bin/env python3
# Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.

"""Generate the raw arithmetic and exact execution adapters for two SM3 forms."""

from argparse import ArgumentParser

from gen_reg_data import HEADER, MODEL, STD

from module_header import module_source as lean_module_source


FORMS = (
    ("ss1", (4811,), ("Vm", "Vn", "Va"), (12, 7)),
    ("partw2", (4809, 4810), ("Vm", "Vn", "Vd"), (7, 7, 7, 7, 15, 15, 23)),
)


MATH = """
def ss1Math (Vm Vn Va : BitVec 128) : BitVec 128 :=
  let sum := rotateLeft (Sail.BitVec.extractLsb Vn 127 96) 12 +
    Sail.BitVec.extractLsb Vm 127 96 + Sail.BitVec.extractLsb Va 127 96
  rotateLeft sum 7 +++ (0 : BitVec 96)

def partw2Math (Vm Vn Vd : BitVec 128) : BitVec 128 :=
  let lanes := rotateLeft (Sail.BitVec.extractLsb Vm 127 96) 7 +++
    rotateLeft (Sail.BitVec.extractLsb Vm 95 64) 7 +++
    rotateLeft (Sail.BitVec.extractLsb Vm 63 32) 7 +++
    rotateLeft (Sail.BitVec.extractLsb Vm 31 0) 7
  let tmp := Vn ^^^ lanes
  let result := Vd ^^^ tmp
  let delta := mix (rotateLeft (Sail.BitVec.extractLsb tmp 31 0) 15)
  (Sail.BitVec.extractLsb result 127 96 ^^^ delta) +++ Sail.BitVec.extractLsb result 95 0
"""


def generate_case(model, name, sites, vars_, rotations):
    method = f"execute_aarch64_instrs_vector_crypto_sm3_sm3{name}"
    frozen = model.split(f"def {method} ", 1)[1].split("\n\n", 1)[0]
    arithmetic = frozen.split(f"occLabel {sites[-1]}", 1)[1].split("\n", 1)[1]
    arithmetic = arithmetic.split("\n  (V_set d 128 result)", 1)[0]
    bindx = "a" if name == "ss1" else "d"
    model_args = "a.val d.val m.val n.val" if name == "ss1" else "d.val m.val n.val"
    params = "d n m a" if name == "ss1" else "d n m"
    seeds = ("result",) if len(sites) == 1 else ("result", "tmp")
    effect = "\n".join(
        f"    let {seed} ← (( do (undefined_bitvector_at (← occLabel {site}) 128) ) : SailM (BitVec 128) )"
        for seed, site in zip(seeds, sites))
    operands = " ".join(vars_)
    body_args = operands + " " + " ".join(seeds)
    pure_args = f"(readV m 128 r) (readV n 128 r) (readV {bindx} 128 r)"
    yields = "\n".join(f"  apply Eq.trans (bind_ok _ (rotate {n} (by decide) _))" for n in rotations)
    simplify = "lowerWords, upperWord, lowerExtract, upperExtract, Zeros" if name == "ss1" else "overwrite128, full128, upperWord, mix"
    finish = """  let v := rotateLeft
    (rotateLeft (Sail.BitVec.extractLsb Vn 127 96) 12 + Sail.BitVec.extractLsb Vm 127 96 +
      Sail.BitVec.extractLsb Va 127 96) 7
  have hp : Sail.BitVec.updateSubrange (Sail.BitVec.updateSubrange result 127 96 v) 95 0 (Zeros (n := 96)) =
      v +++ (0 : BitVec 96) := by
    have zero : Zeros (n := 96) = 0 := by decide
    rw [lowerWords, upperWord, upperExtract, zero]
  exact congrArg (fun x => V_set d.val 128 x s) hp
""" if name == "ss1" else f"""  apply congrArg (fun v => V_set d.val 128 v s)
  simp only [{name}Math, Sail.BitVec.castWidth_eq, {simplify}]
"""
    draw_steps = "\n".join(
        "    apply Eq.trans (bind_ok _ (draw128 " + str(site) + " " +
        ("u" if i == 0 else f"(bumpState {sites[i - 1]} u)") + "))"
        for i, site in enumerate(sites))
    store_args = "(readV m 128 u.regs) (readV n 128 u.regs) " + f"(readV {bindx} 128 u.regs)"
    return f"""
private noncomputable def {name}Store (d : Fin 32) ({body_args} : BitVec 128) : SailM Unit := do
{arithmetic}
  V_set d.val 128 result

private theorem {name}Store_run (d : Fin 32) ({body_args} : BitVec 128) (s : State) :
    {name}Store d {body_args} s = V_set d.val 128 ({name}Math {operands}) s := by
  have rotate (k : Nat) (hk : k ≤ 32) (x : BitVec 32) :
      ROL x (Int.ofNat k) s = .ok (rotateLeft x k) s := rotateLeft_run x k hk s
  unfold {name}Store
{yields}
{finish}
def {name}Value ({params} : Fin 32) (r : Regs) : BitVec 128 :=
  {name}Math {pure_args}

theorem {name}Value_reads ({params} : Fin 32) : ReadsRegs VectorResult.reads ({name}Value {params}) := by
  intro r r' h
  have hn := agree_Z h n (VectorResult.reads_z n)
  have hm := agree_Z h m (VectorResult.reads_z m)
  have hx := agree_Z h {bindx} (VectorResult.reads_z {bindx})
  simp [{name}Value, readV, hn, hm, hx]

def {name}Sites : List Nat := [{", ".join(map(str, sites))}]

private noncomputable def {name}Model ({params} : Fin 32) : SailM Unit := do
  AArch64_CheckFPAdvSIMDEnabled ()
  let Vm ← V_read m.val 128
  let Vn ← V_read n.val 128
  let {vars_[-1]} ← V_read {bindx}.val 128
{effect.replace("    let", "  let")}
  {name}Store d {body_args}

private theorem {name}model_eq ({params} : Fin 32) :
    {method} {model_args} = {name}Model {params} := rfl

private theorem {name}Model_result ({params} : Fin 32) :
    VectorResult.ResultEquation ({name}Model {params}) {name}Sites d ({name}Value {params}) := by
  intro s
  have read128 (i : Fin 32) (u : State) := readV_run i 128 (by simp [Width]) u
  unfold {name}Model
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e u => simp only [bind, EStateM.bind, checked]
  | ok unused u =>
    apply Eq.trans (bind_ok _ checked)
    apply Eq.trans (bind_ok _ (read128 m u))
    apply Eq.trans (bind_ok _ (read128 n u))
    apply Eq.trans (bind_ok _ (read128 {bindx} u))
{draw_steps}
    exact {name}Store_run d {store_args} {("_ " * (len(sites) + 1)).strip()}

theorem {name}Model_run ({params} : Fin 32) :
    VectorResult.ResultEquation ({method} {model_args}) {name}Sites d ({name}Value {params}) :=
  ({name}model_eq {params}).symm ▸ {name}Model_result {params}

#print axioms {name}Model_run
"""


def generate():
    model = MODEL.with_name("M0885.lean").read_text()
    return f"""{HEADER}
import IsaWitness.Std.Forms.Crypto.Sm3Words
import IsaWitness.Std.Kit.VectorResult

/-! Exact scalar-word SM3 operations. Generated by `tools/gen_sm3_short.py`. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.VectorLanes IsaWitness.Std.SimdAccess IsaWitness.Std.SimdReg
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.Std.Forms.Crypto.Sm3
private theorem bind_ok {{α β : Type}} {{compute : SailM α}} {{s t : State}} {{x : α}}
    (next : α → SailM β) (h : compute s = .ok x t) :
    EStateM.bind compute next s = next x t := by
  simp only [EStateM.bind, h]

private theorem draw128 (site : Nat) (s : State) :
    (( do (undefined_bitvector_at (← occLabel site) 128) ) : SailM (BitVec 128) ) s =
      .ok (oracleChoiceSource.chooseAt (Primitive.bitvector 128) (nextLabel site s)
        (bumpState site s).choiceState) (bumpState site s) := rfl


{MATH}
{''.join(generate_case(model, *form) for form in FORMS)}
end IsaWitness.Std.Forms.Crypto.Sm3
"""


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    path = STD / "Forms/Crypto/Sm3Short.lean"
    source = generate()
    source = lean_module_source(source)
    if args.check:
        assert path.read_text() == source
    else:
        path.write_text(source)


if __name__ == "__main__":
    main()
