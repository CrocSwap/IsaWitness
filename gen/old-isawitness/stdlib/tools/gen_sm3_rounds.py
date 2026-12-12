#!/usr/bin/env python3
# Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.

"""Generate SM3 TT1/TT2 round arithmetic and state-threading equations."""

from argparse import ArgumentParser
import re

from gen_reg_data import HEADER, MODEL, STD

from module_header import module_source as lean_module_source


CASES = (("tt1a", 4812), ("tt1b", 4813), ("tt2a", 4814), ("tt2b", 4815))


def parse_round(model, suffix):
    method = f"execute_aarch64_instrs_vector_crypto_sm3_sm3{suffix}"
    raw = model.split(f"def {method} ", 1)[1].split("\n\n", 1)[0]
    tail = raw.split("  let result ← (( do (undefined_bitvector_at", 1)[1].split("\n", 1)[1]
    return tail.split("\n  (V_set d 128 result)", 1)[0], method


def pure_tail(raw):
    slots = []
    effects = []
    pure = []
    for statement in re.split(r"\n(?=  let )", raw):
        if "←" in statement:
            read = re.fullmatch(r"  let (\w+) ← \(\( do \(Elem_read Vm i 32\) \) : SailM \(BitVec 32\) \)", statement)
            if read:
                pure.append(f"  let {read[1]} := element Vm i 32")
                effects.append("element_run vm i 32 hi' s")
                continue
            rotation = re.fullmatch(
                r"  let (\w+) ← \(\( do \(ROL (.+) (\d+)\) \) : SailM \(BitVec 32\) \)",
                statement,
                re.DOTALL,
            )
            assert rotation, statement
            effects.append(f"rot {rotation[3]} (by decide) _")
            pure.append(f"  let {rotation[1]} := rotateLeft {rotation[2]} {rotation[3]}")
            continue
        if statement.startswith("  let result"):
            update = re.search(r"Sail\.BitVec\.updateSubrange result (\d+) (\d+) ", statement)
            assert update, statement
            lo = int(update[2])
            assert int(update[1]) == lo + 31 and lo == 32 * len(slots)
            rest = statement[update.end():]
            # Cast wrappers are introduced as a type ascription on the whole update.
            rest = re.sub(r"\) : \(BitVec 128\)\)$", "", rest) if " : (BitVec 128))" in rest else rest[:-1]
            assert rest
            slot = f"lane{lo // 32}"
            slots.append(slot)
            pure.append(f"  let {slot} : BitVec 32 := {rest}")
            continue
        pure.append(statement)
    assert len(slots) == 4
    return "\n".join(pure + ["  " + " +++ ".join(reversed(slots))]), effects


def generate_case(model, suffix, site):
    raw, method = parse_round(model, suffix)
    pure, effects = pure_tail(raw)
    yields = "\n".join(f"  apply Eq.trans (bind_ok _ ({effect}))" for effect in effects)
    return f"""
def {suffix}Math (i : Nat) (Vd Vn Vm : BitVec 128) : BitVec 128 :=
{pure}

private noncomputable def {suffix}Store (d : Fin 32) (i : Nat)
    (Vd Vn Vm result : BitVec 128) : SailM Unit := do
{raw}
  V_set d.val 128 result

private theorem {suffix}Store_run (d : Fin 32) (i : Nat) (hi : i < 4)
    (vd vn vm seed : BitVec 128) (s : State) :
    {suffix}Store d i vd vn vm seed s = V_set d.val 128 ({suffix}Math i vd vn vm) s := by
  have hi' : (i + 1) * 32 ≤ 128 := by omega
  have rot (k : Nat) (hk : k ≤ 32) (x : BitVec 32) :
      ROL x (Int.ofNat k) s = .ok (rotateLeft x k) s := rotateLeft_run x k hk s
  unfold {suffix}Store
{yields}
  exact congrArg (fun v => V_set d.val 128 v s) (Sha1.replaceWords seed _ _ _ _)

def {suffix}Value (i : Nat) (d n m : Fin 32) (r : Regs) : BitVec 128 :=
  {suffix}Math i (readV d 128 r) (readV n 128 r) (readV m 128 r)

theorem {suffix}Value_reads (i : Nat) (d n m : Fin 32) :
    ReadsRegs VectorResult.reads ({suffix}Value i d n m) := by
  intro r r' same
  have hd := agree_Z same d (VectorResult.reads_z d)
  have hn := agree_Z same n (VectorResult.reads_z n)
  have hm := agree_Z same m (VectorResult.reads_z m)
  simp [{suffix}Value, readV, hd, hn, hm]

def {suffix}Sites : List Nat := [{site}]

theorem {suffix}Model_run (i : Nat) (hi : i < 4) (d n m : Fin 32) :
    VectorResult.ResultEquation ({method} d.val i m.val n.val)
      {suffix}Sites d ({suffix}Value i d n m) := by
  intro s
  have read128 (i : Fin 32) (u : State) := readV_run i 128 (by simp [Width]) u
  change (do
    AArch64_CheckFPAdvSIMDEnabled ()
    let mVal ← V_read m.val 128
    let nVal ← V_read n.val 128
    let dVal ← V_read d.val 128
    let seed ← undefined_bitvector_at (← occLabel {site}) 128
    {suffix}Store d i dVal nVal mVal seed) s = _
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e u => simp only [bind, EStateM.bind, checked]
  | ok unused u =>
    simp only [bind, EStateM.bind, checked, read128, occLabel_run, PreSail.undefined_bitvector_at,
      PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure,
      {suffix}Store_run d i hi, {suffix}Sites, {suffix}Value, BtiStep.bumpsState, List.foldl_cons, List.foldl_nil]

#print axioms {suffix}Model_run
"""


def generate():
    model = MODEL.with_name("M0885.lean").read_text()
    return f"""{HEADER}
import IsaWitness.Std.Forms.Crypto.Sha1Math
import IsaWitness.Std.Kit.VectorResult

/-! SM3 round results and exact execution. Generated by `tools/gen_sm3_rounds.py`. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.VectorLanes IsaWitness.Std.SimdAccess IsaWitness.Std.SimdReg
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096

namespace IsaWitness.Std.Forms.Crypto.Sm3
private theorem bind_ok {{α β : Type}} {{compute : SailM α}} {{s : State}} {{x : α}}
    (next : α → SailM β) (h : compute s = .ok x s) :
    EStateM.bind compute next s = next x s := by
  simp only [EStateM.bind, h]

{''.join(generate_case(model, *case) for case in CASES)}
end IsaWitness.Std.Forms.Crypto.Sm3
"""


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    path = STD / "Forms/Crypto/Sm3Rounds.lean"
    source = generate()
    source = lean_module_source(source)
    if args.check:
        assert path.read_text() == source
    else:
        path.write_text(source)


if __name__ == "__main__":
    main()
