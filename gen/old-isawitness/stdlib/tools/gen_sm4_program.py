#!/usr/bin/env python3
# Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.

"""Generate SM4 byte and round folds from the frozen encryption and key code."""

from argparse import ArgumentParser
import re

from gen_reg_data import HEADER, MODEL, STD

from module_header import module_renderer

lean_module_source = module_renderer(
    "byteStep",
)


FORMS = (
    ("enc", "Vn", (4816, 4817), ("intval", "roundkey"), (2, 10, 18, 24)),
    ("enckey", "Vm", (4818, 4819), ("const", "intval"), (13, 23)),
)


def parse_case(model, shape):
    method = f"execute_aarch64_instrs_vector_crypto_sm4_sm4{shape}"
    source = model.split(f"def {method} ", 1)[1].split("\n\n", 1)[0]
    loop = source.split("  let (", 1)[1].split(" ← ", 1)[1].split("\n  (V_set", 1)[0]
    round_code = loop.split("        loop_vars ← do\n", 1)[1].split("      (pure loop_vars)", 1)[0]
    round_code = "\n".join(line[8:] for line in round_code.splitlines())
    inner = round_code.split("  let intval ← ", 1)[1].split("\n  let w__3", 1)[0]
    return method, loop, round_code, inner


def translate_round(raw, inner, keys, seeds):
    result = raw.replace(inner, "(modelSubstitute intval)")
    raw_round = re.sub(r"\(pure \(\(([^\n]+)\)\)\)", r"pure (.yield (\1))", result)
    pure = re.sub(
        rf"\(\( do \(Elem_read {keys} index 32\) \) : SailM \(BitVec 32\) \)",
        "element keys lane 32",
        result,
    )
    pure = pure.replace("(modelSubstitute intval)", "substitute intval")
    pure = re.sub(r"\(\( do \(ROL intval (\d+)\) \) : SailM \(BitVec 32\) \)", r"rotateLeft intval \1", pure)
    pure = re.sub(r"\(pure \(\(([^\n]+)\)\)\)", r"(\1)", pure)
    pure = pure.replace(" ← ", " := ")
    assert "SailM" not in pure
    return raw_round, pure


def generate_case(model, shape, keys, sites, acc, rotations):
    method, loop, round_code, inner = parse_case(model, shape)
    raw, pure = translate_round(round_code, inner, keys, acc)
    first, second = acc
    inputs = "d n" if shape == "enc" else "d n m"
    exec_args = "d.val n.val" if shape == "enc" else "d.val m.val n.val"
    read_key = "n" if shape == "enc" else "m"
    read_base = "d" if shape == "enc" else "n"
    seed_vars = ("intval", "roundkey") if shape == "enc" else ("intval", "const")
    proof_steps = ["  apply Eq.trans (bind_ok _ (element_run keys lane 32 bound s))",
                   "  apply Eq.trans (bind_ok _ (substitute_run _ s))"]
    proof_steps += [f"  apply Eq.trans (bind_ok _ (rotate {k} (by decide) _))" for k in rotations]
    proof_steps.append("  rfl")
    steps = "\n".join(proof_steps)
    return f"""
def {shape}Round (keys : BitVec 128) (lane : Nat) (roundresult : BitVec 128) : Acc :=
{pure}

private noncomputable def {shape}Step ({keys} : BitVec 128) (index : Int) (a : Acc) :
    SailM (ForInStep Acc) := do
  let roundresult := a.2.2
{raw}

private theorem {shape}Step_run (keys : BitVec 128) (lane : Nat) (hl : lane < 4) (a : Acc) (s : State) :
    {shape}Step keys lane a s = .ok (.yield ({shape}Round keys lane a.2.2)) s := by
  have bound : (lane + 1) * 32 ≤ 128 := by omega
  have rotate (k : Nat) (hk : k ≤ 32) (x : BitVec 32) :
      ROL x (Int.ofNat k) s = .ok (rotateLeft x k) s := rotateLeft_run x k hk s
  unfold {shape}Step
{steps}

private noncomputable def {shape}Loop ({keys} roundresult : BitVec 128)
    ({first} {second} : BitVec 32) : SailM Acc :=
    {loop}

private theorem {shape}Loop_run (keys r : BitVec 128) (a b : BitVec 32) (s : State) :
    {shape}Loop keys r a b s =
      .ok ((List.range' 0 4).foldl (fun (acc : Acc) lane => {shape}Round keys lane acc.2.2) (a, b, r)) s := by
  change EStateM.bind
    (forIn (m := SailM) (RangeFold.bounds 4) (a, b, r) ({shape}Step keys)) (fun v => pure v) s = _
  simp only [EStateM.bind, RangeFold.run 4 _ _ ({shape}Step_run keys), pure, EStateM.pure]

def {shape}Math (keys r : BitVec 128) : BitVec 128 :=
  (List.range' 0 4).foldl (fun v lane => ({shape}Round keys lane v).2.2) r

private theorem {shape}Fold (keys r : BitVec 128) (a b : BitVec 32) (lanes : List Nat) :
    (lanes.foldl (fun (acc : Acc) lane => {shape}Round keys lane acc.2.2) (a, b, r)).2.2 =
      lanes.foldl (fun v lane => ({shape}Round keys lane v).2.2) r := by
  induction lanes generalizing a b r with
  | nil => rfl
  | cons lane rest ih =>
    simp only [List.foldl_cons]
    obtain ⟨a', b', r'⟩ := {shape}Round keys lane r
    exact ih r' a' b'

def {shape}Value ({inputs} : Fin 32) (r : Regs) : BitVec 128 :=
  {shape}Math (readV {read_key} 128 r) (readV {read_base} 128 r)

theorem {shape}Value_reads ({inputs} : Fin 32) : ReadsRegs VectorResult.reads ({shape}Value {inputs}) := by
  intro r r' h
  have hk := agree_Z h {read_key} (VectorResult.reads_z {read_key})
  have hb := agree_Z h {read_base} (VectorResult.reads_z {read_base})
  simp [{shape}Value, readV, hk, hb]

def {shape}Sites : List Nat := [{sites[0]}, {sites[1]}]

private noncomputable def {shape}Model ({inputs} : Fin 32) : SailM Unit := do
  AArch64_CheckFPAdvSIMDEnabled ()
  let keys ← V_read {read_key}.val 128
  let {seed_vars[0]} ← undefined_bitvector_at (← occLabel {sites[0]}) 32
  let {seed_vars[1]} ← undefined_bitvector_at (← occLabel {sites[1]}) 32
  let src ← V_read {read_base}.val 128
  let out ← {shape}Loop keys src {first} {second}
  V_set d.val 128 out.2.2

private theorem {shape}Model_eq ({inputs} : Fin 32) :
    {method} {exec_args} = {shape}Model {inputs} := rfl

theorem {shape}Model_run ({inputs} : Fin 32) :
    VectorResult.ResultEquation
      ({method} {exec_args}) {shape}Sites d ({shape}Value {inputs}) := by
  rw [{shape}Model_eq]
  intro s
  have read128 (i : Fin 32) (u : State) := readV_run i 128 (by simp [Width]) u
  have regs (site : Nat) (u : State) : (bumpState site u).regs = u.regs := rfl
  unfold {shape}Model
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e u => simp only [bind, EStateM.bind, checked]
  | ok unused u =>
    simp only [bind, EStateM.bind, checked, read128, occLabel_run, PreSail.undefined_bitvector_at,
      PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, regs,
      {shape}Loop_run, {shape}Fold, {shape}Sites, {shape}Value, {shape}Math,
      BtiStep.bumpsState, List.foldl_cons, List.foldl_nil]

#print axioms {shape}Model_run
"""


def generate():
    model = MODEL.with_name("M0885.lean").read_text()
    _, _, _, loop = parse_case(model, "enc")
    _, _, _, key_loop = parse_case(model, "enckey")
    assert loop == key_loop
    return f"""{HEADER}
import IsaWitness.Std.Kit.RangeFold
import IsaWitness.Std.Kit.VectorLanes
import IsaWitness.Std.Kit.VectorResult

/-! SM4 byte substitution, round folds and exact execution. Generated by `tools/gen_sm4_program.py`. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.VectorLanes IsaWitness.Std.SimdReg IsaWitness.Std.SimdAccess
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.Crypto.Sm4

abbrev Acc := BitVec 32 × BitVec 32 × BitVec 128

private def byteStep (v : BitVec 32) (i : Nat) : BitVec 32 := insert v i 8 (Sbox (element v i 8))

def substitute (v : BitVec 32) : BitVec 32 :=
  (List.range' 0 4).foldl byteStep v

private noncomputable def modelByte (i : Int) (v : BitVec 32) : SailM (ForInStep (BitVec 32)) := do
  let x ← Elem_read v i 8
  let out ← Elem_set v i 8 (Sbox x)
  pure (.yield out)

private theorem modelByte_run (i : Nat) (bound : i < 4) (v : BitVec 32) (s : State) :
    modelByte i v s = .ok (.yield (byteStep v i)) s := by
  have h : (i + 1) * 8 ≤ 32 := by omega
  simp only [modelByte, byteStep, bind, EStateM.bind, pure, EStateM.pure,
    element_run v i 8 h, insert_run v i 8 _ h]

private noncomputable def modelSubstitute (intval : BitVec 32) : SailM (BitVec 32) :=
    {loop}

private theorem substitute_run (x : BitVec 32) (s : State) :
    modelSubstitute x s = .ok (substitute x) s := by
  change EStateM.bind
    (forIn (m := SailM) (RangeFold.bounds 4) x modelByte) (fun v => pure v) s = _
  simp only [EStateM.bind, RangeFold.run 4 _ _ modelByte_run, pure, EStateM.pure, substitute]

private theorem bind_ok {{α β : Type}} {{compute : SailM α}} {{s : State}} {{x : α}}
    (next : α → SailM β) (h : compute s = .ok x s) :
    EStateM.bind compute next s = next x s := by
  simp only [EStateM.bind, h]

{''.join(generate_case(model, *form) for form in FORMS)}
end IsaWitness.Std.Forms.Crypto.Sm4
"""


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    path = STD / "Forms/Crypto/Sm4Program.lean"
    source = generate()
    source = lean_module_source(source)
    if args.check:
        assert path.read_text() == source
    else:
        path.write_text(source)


if __name__ == "__main__":
    main()
