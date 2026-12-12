#!/usr/bin/env python3
# Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
"""Generate exact single-register ASIMD structure load/store forms."""
from argparse import ArgumentParser
from pathlib import Path

from gen_reg_data import HEADER, MODEL, STD, inventory

from module_header import module_renderer

lean_module_source = module_renderer(
    "program_effects",
)

OUTPUT = STD / "Forms/SimdStructure/SingleStructureForms.lean"
PROFILES = (
    ("Ld1Lane", "ld1_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb", True, False, 4338, "M1357"),
    ("St1LanePost", "st1_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc", False, True, 4355, "M1359"),
)


def source_decode(form, module):
    source = MODEL.with_name(module + ".lean").read_text()
    start = source.index("def decode_" + form + " ")
    begin = source.index(" := do\n", start) + len(" := do\n")
    end = source.index("\n\ndef ", begin)
    return (source[begin:end].rstrip()
            .replace("execute_aarch64_instrs_memory_vector_single_no_wb", "exec")
            .replace("MemOp_LOAD", "MemOp.MemOp_LOAD")
            .replace("MemOp_STORE", "MemOp.MemOp_STORE")
            .replace("((Error_Undefined ()))", "(.Error_Undefined ())"))


def form_source(name, form, load, post, site, module):
    _, _, see = inventory(form)
    load_text, post_text = str(load).lower(), str(post).lower()
    load_bit = int(load)
    offset = "(some x.rm)" if post else "none"
    offset_param = " (Rm : BitVec 5)" if post else " (o2 : BitVec 1)"
    offset_arg = "x.rm" if post else "0#1"
    args = f"x.rt x.rn x.size x.s (opcode x) {offset_arg} 0#1 {load_bit}#1 x.q"
    site_list = f"[{site}]" if post else f"[7, {site}]"
    fields = "⟨q, rm, scale, s, size, rn, rt⟩" if post else "⟨q, scale, s, size, rn, rt⟩"
    capture_m = "" if post else "let unused ← __UNKNOWN_integer (); "
    unused = "0" if post else "unused"
    replicate = '''  | some (.replicate sz) =>
    exec sz.bits sz.lane.bits index m .MemOp_LOAD
      x.rn.toNat false true 1 x.rt.toNat (structureTag x.rn off) off.isSome
''' if load else ''
    raw_rm = "(fun rm => (rm.toNat : Int))"
    return f"""
namespace {name}

def opcode (x : Fields) : BitVec 3 := x.scale +++ 0#1

def operands (x : Fields) : Option (SingleStructureFormat {load_text}) :=
  singleStructureFormat {load_text} x.scale x.size x.s x.q

noncomputable def model (x : Fields) : SailM Unit :=
  match operands x with
  | none => sailThrow (.Error_Undefined ())
  | some shape => singleStructureModel {load_text} shape x.rn {offset} (target x.rt)

def program (x : Fields) : Prog :=
  match operands x with
  | none => .raise (fun _ => .Error_Undefined ())
  | some shape => singleStructureProg {load_text} shape x.rn {offset} (target x.rt)

private noncomputable def rawModel (exec : RawSingleExec) (x : Fields) (unused index : Int) : SailM Unit :=
  let off : Option (BitVec 5) := {offset}
  let quad := x.q == 1#1
  let m := off.elim unused {raw_rm}
  match operands x with
  | none => sailThrow (.Error_Undefined ())
  | some (.lane width lane) =>
    exec (StructureSize.bits ⟨quad, width⟩) width.bits lane.val m (structureOp {load_text})
      x.rn.toNat false false 1 x.rt.toNat (structureTag x.rn off) off.isSome
{replicate}
private noncomputable def sourceDecode (exec : RawSingleExec) (Rt Rn : BitVec 5)
    (size : BitVec 2) (S : BitVec 1) (opcode : BitVec 3){offset_param} (R L Q : BitVec 1) : SailM Unit := do
{source_decode(form, module)}

private theorem decodeShape (exec : RawSingleExec) (x : Fields) :
    sourceDecode exec {args} =
      (do {capture_m}let index ← undefined_int_at (← occLabel {site}) ()
          __ArmCertEndOfDecode (); rawModel exec x {unused} index : SailM Unit) := by
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rcases x with {fields}
  rcases Regime.bit2_cases scale with rfl | rfl | rfl | rfl <;>
    rcases Regime.bit2_cases size with rfl | rfl | rfl | rfl <;>
    rcases Regime.bit1_cases s with rfl | rfl <;> rcases Regime.bit1_cases q with rfl | rfl <;>
    simp (config := {{decide := true}}) only [sourceDecode, opcode, operands, rawModel, singleStructureFormat,
      structureOp, structureTag, Option.isSome_none, Option.isSome_some, Option.elim, StructureSize.bits,
      StructureLaneSize.bits, StructureLaneSize.bytes, ArmFull.assert, PreSail.assert,
      bind_assoc, pure_bind, Bool.true_eq, Bool.false_eq_true, Bool.false_or, Bool.true_or, ↓reduceIte,
      nat, tagRN, scale0, scale1, scale2, scale3, elementWidth0, elementWidth1, elementWidth2, elementWidth3, dite_true, dite_false] <;> rfl

private theorem raw_eq (x : Fields) (unused index : Int) :
    rawModel execute_aarch64_instrs_memory_vector_single_no_wb x unused index = model x := by
  cases shape : operands x with
  | none => simp only [rawModel, model, shape]
  | some sh =>
    rw [show rawModel execute_aarch64_instrs_memory_vector_single_no_wb x unused index =
      singleRawModel (x.q == 1#1) {load_text} sh x.rn {offset} (target x.rt) unused index by
        cases sh <;> simp only [rawModel, singleRawModel, shape] <;> rfl,
      singleRaw_eq]
    simp only [model, shape]

private theorem decodeFields (x : Fields) :
    decode_{form} {args} =
      (do {capture_m}let _ ← undefined_int_at (← occLabel {site}) ()
          __ArmCertEndOfDecode (); model x : SailM Unit) := by
  change sourceDecode execute_aarch64_instrs_memory_vector_single_no_wb {args} = _
  rw [decodeShape]
  simp only [raw_eq]

theorem decode_eq : BtiStep.DecodeEq encode model {see} {site_list} := by
  intro real _ x pc s ready
  rw [(binding x).dispatch real pc s ready]
  let marked : State := {{s with regs := Register.SEE.set {see} s.regs}}
  have h := congrFun (decodeFields x) marked
  simpa only [__UNKNOWN_integer, BtiStep.bumpsState, List.foldl_cons, List.foldl_nil, occLabel_run,
    PreSail.undefined_int_at, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure,
    EStateM.pure, bind, EStateM.bind, marked, opcode] using h

theorem program_run (x : Fields) (s : State) (ready : MemStep.MemReady s) :
    model x s = (program x).run s := by
  cases sh : operands x with
  | none => simp only [model, program, sh]; rfl
  | some shape =>
    simp only [model, program, sh]
    exact singleStructure_run {load_text} shape x.rn {offset} (target x.rt) s ready

def exec : BtiStep.ExecSpec Fields where
  prog := program
  reads := vectorMemoryReads
  bti_reads := vector_bti
  prog_reads x := by
    cases sh : operands x with
    | none =>
      simp only [program, sh]
      exact .raise (by intros; rfl)
    | some shape =>
      simp only [program, sh]
      exact singleStructure_reads {load_text} shape x.rn {offset} (target x.rt)

noncomputable def spec : FormSpec form :=
  BtiStep.spec exec {site_list} encode encode_mask encode_inj (fun w h _ => encode_onto w h) (by decide) rfl

theorem step : StepTheorem spec := MemStep.spec_step decode_eq program_run

private theorem program_effects (x : Fields) : StructureEffectsAt {load_text} {post_text} (program x) := by
  cases sh : operands x with
  | none => simp only [program, sh]; exact .raise _
  | some shape =>
    simp only [program, sh]
    exact singleStructure_effects {load_text} shape x.rn {offset} (target x.rt)

noncomputable def effects : FormEffects spec :=
  BtiStep.effects exec {site_list} encode (structureWrites {load_text} {post_text})
    (fun x => (program_effects x).writes)
    (structureCalls {load_text}) (fun x => (program_effects x).calls)
    (structureChoices {load_text}) (fun x => (program_effects x).choices)
    true (fun h => Bool.noConfusion h)

noncomputable def witness : FormWitness form where
  spec := spec
  step := step
  effects := effects

#isaw_lint spec
#print axioms step
#print axioms witness

end {name}
"""


def generate():
    return HEADER + r"""
import IsaWitness.Std.Forms.SimdStructure.AdditionalBinding
import IsaWitness.Std.Forms.SimdStructure.Decode
import IsaWitness.Std.Kit.LoadStore.SIMDSingleStructure
import IsaWitness.Std.Kit.BtiEffects

/-! Exact ASIMD single-register structures. Generated by tools/gen_simd_single_structure_forms.py. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.LdstKit
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.Std.Forms.SimdStructure

private abbrev RawSingleExec :=
  Nat → Nat → Int → Int → MemOp → Nat → Bool → Bool → Nat → Nat → Bool → Bool → SailM Unit

private theorem tagRN (r : BitVec 5) : ((r.toNat : Int) != 31) = (r.toNat != 31) := by
  apply Bool.eq_iff_iff.mpr
  simp only [bne_iff_ne]
  omega

private theorem scale0 : ((Sail.BitVec.extractLsb (0#2 +++ 0#1) 2 1).toNat : Int) = 0 := rfl
private theorem scale1 : ((Sail.BitVec.extractLsb (1#2 +++ 0#1) 2 1).toNat : Int) = 1 := rfl
private theorem scale2 : ((Sail.BitVec.extractLsb (2#2 +++ 0#1) 2 1).toNat : Int) = 2 := rfl
private theorem scale3 : ((Sail.BitVec.extractLsb (3#2 +++ 0#1) 2 1).toNat : Int) = 3 := rfl

private theorem elementWidth0 : _shl_int_general 8 0 = 8 := by decide +kernel
private theorem elementWidth1 : _shl_int_general 8 1 = 16 := by decide +kernel
private theorem elementWidth2 : _shl_int_general 8 2 = 32 := by decide +kernel
private theorem elementWidth3 : _shl_int_general 8 3 = 64 := by decide +kernel
""" + "".join(form_source(*profile) for profile in PROFILES) + r"""
end IsaWitness.Std.Forms.SimdStructure
"""


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=OUTPUT)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    source = generate()
    source = lean_module_source(source)
    if args.check:
        assert args.output.read_text() == source, args.output
    else:
        args.output.write_text(source)


if __name__ == "__main__":
    main()
