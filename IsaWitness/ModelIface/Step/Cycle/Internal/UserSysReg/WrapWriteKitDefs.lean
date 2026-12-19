/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.BaseDefs
public import IsaWitness.ModelIface.Step.Interface.S3DcVa

@[expose] public noncomputable section
open Sail
open Sail.ConcurrencyInterfaceV1
open ArmFull
open ArmFull.Functions
open IsaWitness.Std
open IsaWitness.Std.Cycle
open IsaWitness.Std.Cycle.Proof
open IsaWitness.ModelIface.Step.S3DcVa
namespace IsaWitness.ModelIface.Step.SysReg.Projected.WrapWrite
set_option autoImplicit false

/-- `m` never returns `.ok`; it always terminates with an allowed exception into `ExecW`/`E`. -/
def GTNoOk (W : Footprint) (sX : State) (E : State → Prop) (m : SailM Unit) : Prop :=
  ∀ s, ExecInvW W sX s →
    match m s with
    | .ok _ _ => False
    | .error (.User e) t =>
        (IsSEE e || IsUNDEFINED e || IsUNPREDICTABLE e || IsExceptionTaken e) = true ∧
        (if IsExceptionTaken e then E t else Weak W sX t)
    | .error _ _ => False

/-- Concrete evaluation of `AArch64_AutoGen_SysRegWrite` on the 18 post-phase encodings. -/
def WritePostEnc (op0 op1 crn crm op2 : Int) : Prop :=
  (op0 = 2 ∧ op1 = 0 ∧ crn = 1 ∧ crm = 0 ∧ op2 = 4) ∨
  (op0 = 2 ∧ op1 = 1 ∧ crn = 7 ∧ (crm = 8 ∨ crm = 9) ∧ op2 = 6) ∨
  (op0 = 3 ∧ crn = 12 ∧ (op1 = 0 ∨ op1 = 4 ∨ op1 = 6) ∧ crm = 11 ∧ (op2 = 5 ∨ op2 = 6 ∨ op2 = 7)) ∨
  (op0 = 3 ∧ op1 = 3 ∧ crn = 9 ∧ crm = 12 ∧ op2 = 4) ∨
  (op0 = 2 ∧ op1 = 3 ∧ crn = 0 ∧ (crm = 4 ∨ crm = 5) ∧ op2 = 0) ∨
  (op0 = 3 ∧ op1 = 0 ∧ crn = 4 ∧ crm = 6 ∧ op2 = 0) ∨
  (op0 = 3 ∧ op1 = 0 ∧ crn = 12 ∧ crm = 12 ∧ (op2 = 6 ∨ op2 = 7)) ∨
  (op0 = 3 ∧ crn = 12 ∧ (op1 = 0 ∨ op1 = 4 ∨ op1 = 6) ∧ crm = 0 ∧ op2 = 2)

/-- `GTME` specialized to states with a fixed register file `r0`. -/
def GTMEAt (W : Footprint) (sX : State) (E : State → Prop) (r0 : Regs)
    (m : SailME Unit Unit) : Prop :=
  ∀ s, ExecInvW W sX s → s.regs = r0 → StepOK (ExecW sX) (Weak W sX) E (SailME.run m s)

end IsaWitness.ModelIface.Step.SysReg.Projected.WrapWrite
