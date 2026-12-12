#!/usr/bin/env python3
# Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.

"""Generate the exact MRS/MSR system-register decode equations."""

from argparse import ArgumentParser
from gen_system_complete import ENCODING_HELPERS, full_witness, witness_section

from gen_reg_data import Field, HEADER, ROOT, STD, encoding, inventory, register_binding

from module_header import module_renderer

lean_module_source = module_renderer(
    *ENCODING_HELPERS,
    "execSpec",
)


BRANCH_EXC_SYS = ROOT / ".model/ArmFull/Fn/M1553.lean", "__DecodeA64_BranchExcSys"
FIELDS = (
    Field("rt", 0, 5), Field("op2", 5, 3), Field("crm", 8, 4),
    Field("crn", 12, 4), Field("op1", 16, 3), Field("o0", 19, 1),
)


def table():
    return """def availableRegisters : List UserSysReg :=
  [.tpidr_el0, .tpidrro_el0, .nzcv, .fpcr, .fpsr, .dczid_el0]

/-- Select the keyed operation from the instruction's actual selector. -/
def userRegister (key : BitVec 16) : Option UserSysReg :=
  availableRegisters.find? (fun item => item.key == key)

theorem userRegister_key (r : UserSysReg) : userRegister r.key = some r := by
  cases r <;> decide

theorem userRegister_selector {key : BitVec 16} {r : UserSysReg}
    (found : userRegister key = some r) : key = r.key :=
  (beq_iff_eq.mp (List.find?_some (p := fun item : UserSysReg => item.key == key) found)).symm
"""


def selector_projections():
    fields = (
        ("op2", 0, 3, "x.op2"), ("crm", 3, 4, "x.crm"),
        ("crn", 7, 4, "x.crn"), ("op1", 11, 3, "x.op1"),
        ("op0", 14, 2, "1#1 +++ x.o0"),
    )
    return "\n".join(f"""theorem selector_{name} (x : Fields) :
    (selector x).extractLsb' {low} {width} = {field} := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [selector, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate {width} (rcases i with _ | i; · simp (config := {{decide := true}}))
  omega
""" for name, low, width, field in fields)


def keyed_step(lr):
    read = str(bool(lr)).lower()
    operation = "read" if lr else "write"
    permission = "" if lr else " (_allowed : r.writable = true)"
    eqs = "\n".join(f"""  have k{field} : r.{field} = {term} := by
    rw [UserSysReg.{field}, ← selected, selector_{field}]"""
                      for field, term in (
                          ("op0", "1#1 +++ x.o0"), ("op1", "x.op1"),
                          ("crn", "x.crn"), ("crm", "x.crm"), ("op2", "x.op2"),
                      ))
    return f"""private theorem keyed_access (r : UserSysReg) (x : Fields) (selected : selector x = r.key) :
    (access x >>= fun _ => execute x) = r.access x.rt {read} := by
{eqs}
  have op0Nat : (1#1 +++ x.o0).toNat = 2 + x.o0.toNat := by
    rcases BitVec.eq_zero_or_eq_one x.o0 with h | h <;> rw [h] <;> decide
  simp only [UserSysReg.access, access, execute, kop0, kop1, kcrn, kcrm, kop2,
    Bool.false_eq_true, ite_false, ite_true, op0Nat] <;> rfl

private def execSpec (r : UserSysReg) : BtiStep.ExecSpec Fields :=
  callBody (fun x => .userSys (.{operation} r x.rt))

/-- Exact step for this user-register key, including the system-access
check and any exception it takes before the execute body. -/
def program (bti : Bool) (r : UserSysReg) (x : Fields) : Prog :=
  BtiStep.decodePrefix form.seeIndex [] (EodCases.eodW bti ((execSpec r).prog x))

theorem step (r : UserSysReg) (x : Fields) (selected : selector x = r.key){permission}
    (real : Type) [SailReal real] (pc : Int) (s : State) (ready : UserReady form s) :
    (__DecodeA64 (real := real) pc (encode x) : SailM Unit) s =
      (program (featureAt s.regs .FEAT_BTI) r x).run s := by
  rw [decode_eq real x pc s ready]
  let atDecode : State := {{ s with regs := Register.SEE.set form.seeIndex s.regs }}
  have execRun : (access x >>= fun _ => execute x) atDecode = ((execSpec r).prog x).run atDecode := by
    rw [show ((execSpec r).prog x).run atDecode = (r.access x.rt {read}) atDecode from
      callBody_run _ _ _]
    rw [keyed_access r x selected]
  exact EodCases.eod_bind (featureAt s.regs .FEAT_BTI) _ _ atDecode rfl ready.aarch64 ready.aa64el0 execRun

#print axioms step
"""


def form_section(name, form, lr):
    decoder = f"decode_{form}"
    mask, value, see = inventory(form)
    args = tuple((f.low, f.width, f.name) for f in FIELDS) + ((21, 1, None),)
    encoded = encoding(form, mask, value, FIELDS)
    binding = register_binding(decoder, see, mask, value, FIELDS, args,
                               dispatcher_source=BRANCH_EXC_SYS)
    return f"""namespace {name}

{encoded}
{binding.replace('private theorem binding', 'theorem binding')}
/-- System-register key at bits 20:5. Bit 20 supplies the high bit of op0. -/
def selector (x : Fields) : BitVec 16 :=
  1#1 +++ x.o0 +++ x.op1 +++ x.crn +++ x.crm +++ x.op2

theorem selector_word (x : Fields) : (encode x).extractLsb' 5 16 = selector x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, selector, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 16 (rcases i with _ | i; · simp (config := {{decide := true}}))
  omega

theorem selected_by_word (x : Fields) {{r : UserSysReg}}
    (found : userRegister ((encode x).extractLsb' 5 16) = some r) :
    selector x = r.key :=
  (selector_word x).symm.trans (userRegister_selector found)

{selector_projections()}
noncomputable def access (x : Fields) : SailM Unit :=
  AArch64_CheckSystemAccess (1#1 +++ x.o0) x.op1 x.crn x.crm x.op2 x.rt {lr}#1

noncomputable def execute (x : Fields) : SailM Unit :=
  execute_aarch64_instrs_system_register_system {str(bool(lr)).lower()} x.crm.toNat x.crn.toNat
    (2 + x.o0.toNat) x.op1.toNat x.op2.toNat x.rt.toNat

/-- Exact dispatcher and access boundary for the subsequent register
interpretation. The check can enter an exception before the register op. -/
theorem decode_eq (real : Type) [SailReal real] (x : Fields) (pc : Int) (s : State)
    (ready : UserReady form s) :
    (__DecodeA64 (real := real) pc (encode x) : SailM Unit) s =
      (do
        __ArmCertEndOfDecode ()
        access x
        execute x) {{ s with regs := Register.SEE.set form.seeIndex s.regs }} := by
  rw [(binding x).dispatch real pc s (BtiStep.ready_see form s ready)]
  rfl

#print axioms decode_eq

{keyed_step(lr)}
end {name}
"""


def register_witness(lr):
    operation = "read" if lr else "write"
    return full_witness(f".accessCheck (1#1 +++ x.o0) x.op1 x.crn x.crm x.op2 x.rt {lr}#1",
                        f".{operation} (2 + x.o0.toNat : Nat) x.op1.toNat x.crn.toNat x.crm.toNat x.op2.toNat x.rt.toNat",
                        "rw [decode_eq real x pc s ready]")


def generate():
    mrs = form_section("Mrs", "mrs_aarch64_instrs_system_register_system", 1)
    msr = form_section("Msr", "msr_reg_aarch64_instrs_system_register_system", 0)
    return f"""{HEADER}
import IsaWitness.Std.Decode.FixedBits
import IsaWitness.Std.Forms.System.Core
import IsaWitness.Std.UserView.EffectsAuto

/-! Generated by `tools/gen_system_registers.py`. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Decode
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096

namespace IsaWitness.Std.Forms.System

{table()}
{mrs}
{msr}
end IsaWitness.Std.Forms.System
""" + witness_section(("Mrs", register_witness(1)), ("Msr", register_witness(0)))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    options = parser.parse_args()
    path = STD / "Forms/System/Registers.lean"
    source = generate()
    source = lean_module_source(source)
    if options.check:
        assert path.read_text() == source, path
    else:
        path.write_text(source)


if __name__ == "__main__":
    main()
