#!/usr/bin/env python3
# Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
"""Generate full SYS and MSR-immediate dispatchers and typed EL0 steps."""
from argparse import ArgumentParser
from gen_system_complete import ENCODING_HELPERS, full_witness, witness_section
from pathlib import Path

from gen_reg_data import Field, HEADER, MODEL, STD, encoding, inventory, register_binding
from gen_system_forms import BRANCH_EXC_SYS

from module_header import module_renderer

lean_module_source = module_renderer(
    *ENCODING_HELPERS,
    "dcZvaBody", "smeBody", "immediateRest", "immediateField", "immediateFinish",
    "daifRouteSail", "daifTrapSail",
)

OUTPUT = STD / "Forms/System/Immediate.lean"
SYS = "sys_aarch64_instrs_system_sysops"
MSR = "msr_imm_aarch64_instrs_system_register_cpsr"
RESERVED = (0xD500405F, 0xD500401F)


def emit_binding(form, fields, args, reserved=()):
    cubes = "[" + ", ".join(f"(0xFFFFFFFF#32, 0x{word:08X}#32)" for word in reserved) + "]"
    mask, value, see = inventory(form, reserved=cubes)
    code = encoding(form, mask, value, fields)
    setup, extra_facts = "", ()
    if reserved:
        code = "namespace Raw\n\n" + code.replace("private theorem field_", "theorem field_").replace(
            "private theorem encode_", "theorem encode_")
        slots = "\n".join(f"""abbrev Fields.{field.name} (x : Fields) := x.val.{field.name}
private theorem field_{field.name} (x : Fields) :
    (encode x).extractLsb' {field.low} {field.width} = x.{field.name} := Raw.field_{field.name} x.val
""" for field in fields)
        valid = " ∧ ".join(f"Raw.encode x ≠ 0x{word:08X}#32" for word in reserved)
        permit = "\n".join(f"""  · exact fun eq => allowed (0xFFFFFFFF#32, 0x{word:08X}#32) (by decide)
      (by rw [eq]; decide)
""" for word in reserved)
        code += f"""
end Raw

abbrev form := Raw.form
abbrev Fields := {{x : Raw.Fields // {valid}}}
def encode (x : Fields) : BitVec 32 := Raw.encode x.val
{slots}
theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := Raw.encode_mask x.val
theorem encode_inj : Function.Injective encode := fun _ _ h => Subtype.ext (Raw.encode_inj h)
theorem encode_onto (w : BitVec 32) (h : w &&& form.mask = form.value)
    (allowed : ∀ c ∈ form.reserved, w &&& c.1 ≠ c.2) : ∃ x, encode x = w := by
  obtain ⟨x, hx⟩ := Raw.encode_onto w h
  refine ⟨⟨x, ?_⟩, hx⟩
  rw [hx]
  constructor
{permit}
"""
        facts = []
        for index, word in enumerate(reserved):
            name = f"reserved{index}"
            part = "1" if index == 0 else "2"
            setup += f"""  have {name} : (encode x == 0x{word:08X}#32) = false :=
    beq_eq_false_iff_ne.mpr x.property.{part}
"""
            facts.append(name)
        extra_facts = tuple(facts)
    bind = register_binding(f"decode_{form}", see, mask, value, fields, args, extra_setup=setup,
                            extra_facts=extra_facts, dispatcher_source=BRANCH_EXC_SYS)
    return code + "\n" + bind.replace("private theorem binding", "theorem binding")


def sys_source():
    fields = (Field("rt", 0, 5), Field("op2", 5, 3), Field("crm", 8, 4),
              Field("crn", 12, 4), Field("op1", 16, 3))
    args = tuple((x.low, x.width, x.name) for x in fields) + ((21, 1, None),)
    return f"""
namespace Sys

{emit_binding(SYS, fields, args)}
noncomputable def access (x : Fields) : SailM Unit :=
  AArch64_CheckSystemAccess 1#2 x.op1 x.crn x.crm x.op2 x.rt 0#1

noncomputable def execute (x : Fields) : SailM Unit :=
  execute_aarch64_instrs_system_sysops false x.crm.toNat x.crn.toNat 1 x.op1.toNat x.op2.toNat x.rt.toNat

noncomputable def body (x : Fields) : SailM Unit :=
  access x >>= fun _ => execute x

theorem decode_eq : BtiStep.DecodeEq encode body form.seeIndex [] := by
  intro real _ x pc s ready
  rw [(binding x).dispatch real pc s ready]
  simp only [body, access, execute, decode_sys_aarch64_instrs_system_sysops, bind_assoc]
  rfl

/-- DC ZVA's typed SYS selector. The register index remains unrestricted. -/
def DcZva (x : Fields) : Prop :=
  x.op1 = 3#3 ∧ x.crn = 7#4 ∧ x.crm = 4#4 ∧ x.op2 = 1#3

private def dcZvaBody : BtiStep.ExecSpec Fields :=
  callBody (fun x => .userSys (.dcZva x.rt))

def program (bti : Bool) (x : Fields) : Prog :=
  BtiStep.decodePrefix form.seeIndex [] (EodCases.eodW bti (dcZvaBody.prog x))

private theorem selected_run (x : Fields) (selected : DcZva x) (s : State) :
    body x s = (dcZvaBody.prog x).run s := by
  obtain ⟨op1, crn, crm, op2⟩ := selected
  rw [show (dcZvaBody.prog x).run s = (UserSysOp.dcZva x.rt).run s from callBody_run _ _ _]
  simp only [body, access, execute, op1, crn, crm, op2, UserSysOp.run]
  rfl

/-- Exact at the DC ZVA selector, including the SYS access check and the model's fault paths. -/
theorem step (x : Fields) (selected : DcZva x)
    (real : Type) [SailReal real] (pc : Int) (s : State) (ready : UserReady form s) :
    (__DecodeA64 (real := real) pc (encode x) : SailM Unit) s =
      (program (featureAt s.regs .FEAT_BTI) x).run s := by
  rw [decode_eq real x pc s (BtiStep.ready_see form s ready)]
  exact EodCases.eod_bind _ _ _ _ rfl ready.aarch64 ready.aa64el0 (selected_run x selected _)

#print axioms decode_eq
#print axioms step

end Sys
"""


def sys_witness():
    return full_witness(".accessCheck 1#2 x.op1 x.crn x.crm x.op2 x.rt 0#1",
                        ".instr 1 x.op1.toNat x.crn.toNat x.crm.toNat x.op2.toNat x.rt.toNat",
                        "rw [decode_eq real x pc s (BtiStep.ready_see form s ready)]\n  unfold body")


def msr_body():
    model = MODEL.with_name("M0871.lean").read_text().split(f"def decode_{MSR} ", 1)[1]
    source = model.split("  (__ArmCertEndOfDecode ())\n", 1)[1].split("\n\n\n", 1)[0]
    source = source.replace("((Error_Undefined ()))", "(.Error_Undefined ())")
    return source.replace("SS_Secure", "SecurityState.SS_Secure").replace("PSTATEField_", "PSTATEField.PSTATEField_")



def msr_body_parts():
    # Split the model body at its action boundaries. The decoder proof checks
    # the factored body against the original model definition.
    access, rest = msr_body().split("\n", 1)
    prefix, rest = rest.split("  let field ← (( do\n", 1)
    field, finish = rest.split(" ) : SailM PSTATEField )\n", 1)
    finish, tail = finish.split("  if (w__16 : Bool)\n", 1)
    route, execution = tail.split("  (execute_aarch64_instrs_system_register_cpsr", 1)
    assert route.startswith("  then\n    (do\n") and route.endswith("      else (pure (())))\n  else (pure (()))\n")
    route = route.removeprefix("  then\n    (do\n").removesuffix(")\n  else (pure (()))\n")
    route = "\n".join(line[4:] for line in route.splitlines())
    route, trap = route.split("  then\n    (do\n", 1)
    assert trap.endswith("  else (pure (()))")
    trap = trap.removesuffix(")\n  else (pure (()))")
    trap = "\n".join(line[4:] for line in trap.splitlines())
    field = "\n".join(line[2:] for line in field.splitlines())
    assert execution.strip() == "field operand)"
    return f"""
private noncomputable def daifTrapSail : SailM Unit := do
{trap}

private noncomputable def daifRouteSail : SailM Unit := do
{route}  then daifTrapSail else pure ()

private noncomputable def immediateField (op1 op2 : BitVec 3) (CRm : BitVec 4) : SailM PSTATEField := do
{field}

private noncomputable def immediateFinish (field : PSTATEField) (operand : BitVec 4) : SailM Unit := do
{finish}  if w__16 then daifRouteSail else pure ()
  execute_aarch64_instrs_system_register_cpsr field operand

private noncomputable def immediateRest (op2 : BitVec 3) (CRm : BitVec 4) (op1 : BitVec 3) : SailM Unit := do
{prefix}  let field ← immediateField op1 op2 CRm
  immediateFinish field operand

noncomputable def bodyFields (op2 : BitVec 3) (CRm : BitVec 4) (op1 : BitVec 3) : SailM Unit := do
{access}
  immediateRest op2 CRm op1
"""

def msr_source():
    fields = (Field("op2", 5, 3), Field("crm", 8, 4), Field("op1", 16, 3))
    args = tuple((x.low, x.width, x.name) for x in fields)
    return f"""
namespace MsrImmediate

{emit_binding(MSR, fields, args, RESERVED)}
def routingError (x : Fields) : Option String :=
  if x.op1 == 0#3 && x.op2 == 0#3 then some "CFINV"
  else if x.op1 == 0#3 && x.op2 == 1#3 then some "XAFLAG"
  else if x.op1 == 0#3 && x.op2 == 2#3 then some "AXFLAG"
  else none

{msr_body_parts()}
noncomputable def body (x : Fields) : SailM Unit := bodyFields x.op2 x.crm x.op1

noncomputable def routedBody (x : Fields) : SailM Unit :=
  match routingError x with
  | some next => sailThrow (.Error_See next)
  | none => do __ArmCertEndOfDecode (); body x

theorem decode_fields (x : Fields) :
    decode_{MSR} x.op2 x.crm x.op1 = routedBody x := by
  unfold decode_{MSR} routedBody routingError body
  by_cases c : (x.op1 == 0#3 && x.op2 == 0#3) = true
  · simp only [c, Bool.true_eq, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind] <;> rfl
  · by_cases y : (x.op1 == 0#3 && x.op2 == 1#3) = true
    · simp only [c, y, Bool.true_eq, Bool.false_eq_true, ite_false, ↓reduceIte, bind_assoc, pure_bind] <;> rfl
    · by_cases a : (x.op1 == 0#3 && x.op2 == 2#3) = true
      · simp only [c, y, a, Bool.true_eq, Bool.false_eq_true, ite_false, ↓reduceIte, bind_assoc, pure_bind] <;> rfl
      · simp only [c, y, a, Bool.true_eq, Bool.false_eq_true, ite_false, ↓reduceIte, bodyFields, immediateRest, immediateField, immediateFinish, daifRouteSail, daifTrapSail, bind_assoc, pure_bind] <;> rfl

theorem decode_eq (real : Type) [SailReal real] (x : Fields) (pc : Int) (s : State)
    (ready : UserReady form s) :
    __DecodeA64 (real := real) pc (encode x) s =
      routedBody x {{ s with regs := Register.SEE.set form.seeIndex s.regs }} := by
  rw [(binding x).dispatch real pc s (BtiStep.ready_see form s ready), decode_fields]
  rfl

/-- The six legal SME start/stop selectors inside the MSR immediate form. -/
inductive SmeControl where
  | stopSm | startSm | stopZa | startZa | stopBoth | startBoth

def SmeControl.crm : SmeControl → BitVec 4
  | .stopSm => 2#4
  | .startSm => 3#4
  | .stopZa => 4#4
  | .startZa => 5#4
  | .stopBoth => 6#4
  | .startBoth => 7#4

def SmeControl.field : SmeControl → PSTATEField
  | .stopSm | .startSm => .PSTATEField_SVCRSM
  | .stopZa | .startZa => .PSTATEField_SVCRZA
  | .stopBoth | .startBoth => .PSTATEField_SVCRSMZA

def fields (ctrl : SmeControl) : Fields :=
  ⟨{{ op1 := 3#3, crm := ctrl.crm, op2 := 3#3 }},
    by cases ctrl <;> decide⟩

private def smeBody (enabled : Bool) (ctrl : SmeControl) : Prog :=
  .bump 4662 <| .bump 4663 <|
    if enabled then
      (callBody (fun x : SmeControl => .userSys (.msrImm 3#3 x.crm 3#3 x.field x.crm))).prog ctrl
    else .raise (fun _ => .Error_Undefined ())

def program (bti enabled : Bool) (ctrl : SmeControl) : Prog :=
  BtiStep.decodePrefix form.seeIndex [] (EodCases.eodW bti (smeBody enabled ctrl))

private theorem fieldDraw (label : ChoiceLabel) (s : State) :
    ∃ v, undefined_PSTATEField label () s = .ok v s :=
  ⟨_, rfl⟩

private theorem selected_run (ctrl : SmeControl) (s : State) (el0 : s.regs.PSTATE.EL = EL0)
    (noTme : featureAt s.regs .FEAT_TME = false) :
    body (fields ctrl) s = (smeBody (featureAt s.regs .FEAT_SME) ctrl).run s := by
  obtain ⟨_, draw⟩ := fieldDraw (nextLabel 4663 (bumpState 4662 s)) (bumpState 4663 (bumpState 4662 s))
  have before (crm : BitVec 4) :=
    SysTable.checkSystemAccess_off 0#2 3#3 4#4 crm 3#3 31#5 0#1 s noTme
  have after (crm : BitVec 4) :=
    SysTable.checkSystemAccess_off 0#2 3#3 4#4 crm 3#3 31#5 0#1 (bumpState 4663 (bumpState 4662 s)) noTme
  have decoderKey : (3#3 +++ 3#3) = 27#6 := by decide
  have noPrivilege : (EL0.toNat <b EL0.toNat) = false := by decide
  change bodyFields 3#3 ctrl.crm 3#3 s = _
  cases hSme : featureAt s.regs .FEAT_SME <;> cases ctrl <;>
    simp (config := {{ decide := true }}) only [bodyFields, immediateRest, immediateField, immediateFinish, smeBody, SmeControl.crm, SmeControl.field,
      Prog.run_bump, Prog.run_raise, callBody_run, Call.run, UserSysOp.run,
      before, after, bind, EStateM.bind, ArmFull.occLabel, occLabel_run, PreSail.undefined_bitvector_at,
      PreSail.chooseAt, PreSail.readReg_apply, pstate_get, el0, noPrivilege, bump_regs, draw,
      BitVec.setWidth_eq, Sail.BitVec.castWidth_eq, decoderKey, HaveSME, feature_run, hSme,
      Bool.not_false, Bool.not_true, Bool.true_eq, Bool.false_eq_true, Bool.and_false,
      ↓reduceIte, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure,
      sailThrow, PreSail.sailThrow] <;> rfl

/-- Exact control transfer on these six selectors in the EL0, TME-disabled
regime. The SME-disabled branch raises Undefined after the same two draws. -/
theorem step (ctrl : SmeControl) (real : Type) [SailReal real] (pc : Int) (s : State)
    (ready : UserReady form s) (noTme : featureAt s.regs .FEAT_TME = false) :
    (__DecodeA64 (real := real) pc (encode (fields ctrl)) : SailM Unit) s =
      (program (featureAt s.regs .FEAT_BTI) (featureAt s.regs .FEAT_SME) ctrl).run s := by
  have routed : routingError (fields ctrl) = none := rfl
  rw [decode_eq real (fields ctrl) pc s ready, routedBody, routed]
  exact EodCases.eod_bind _ _ _ _ rfl ready.aarch64 ready.aa64el0
    (selected_run ctrl _ ready.el0 noTme)

#print axioms decode_eq
#print axioms step

end MsrImmediate
"""


def generate():
    return HEADER + r"""
import IsaWitness.Std.Decode.FixedBits
import IsaWitness.Std.Forms.System.Core
import IsaWitness.Std.UserView.EffectsAuto
import IsaWitness.Std.Kit.Regime
import IsaWitness.Std.Kit.SysTableCore

/-! Exact system-instruction routing. Generated by tools/gen_system_immediate.py. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.Register
open IsaWitness.Std.Decode IsaWitness.Std.Regime
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.Std.Forms.System

""" + sys_source() + msr_source() + r"""
end IsaWitness.Std.Forms.System
""" + witness_section(("Sys", sys_witness()))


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
