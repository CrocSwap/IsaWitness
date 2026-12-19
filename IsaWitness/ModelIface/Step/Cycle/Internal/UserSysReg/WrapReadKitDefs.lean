/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.BaseDefs
public import IsaWitness.ModelIface.Step.Interface.S3DcVa

@[expose] public noncomputable section
open Sail
open Sail.ConcurrencyInterfaceV1
open ArmFull
open IsaWitness.Std
open IsaWitness.Std.Cycle
open IsaWitness.Std.Cycle.Proof
open IsaWitness.ModelIface.Step.S3DcVa
open IsaWitness.ModelIface.Step.SysReg.Projected
namespace IsaWitness.ModelIface.Step.SysReg.Projected.WrapRead
set_option autoImplicit false

def ReadPostNoOk (op0 op1 crn crm op2 : Int) : Prop :=
  (op0 = 3 ∧ crn = 10 ∧ crm = 5 ∧ op2 = 0 ∧ (op1 = 0 ∨ op1 = 4 ∨ op1 = 5)) ∨
  (op0 = 3 ∧ op1 = 0 ∧ crn = 9 ∧ crm = 10 ∧ op2 = 7) ∨
  (op0 = 3 ∧ op1 = 0 ∧ crn = 9 ∧ crm = 14 ∧ (op2 = 1 ∨ op2 = 2)) ∨
  (op0 = 2 ∧ (op1 = 0 ∨ op1 = 1) ∧ crn = 7 ∧ (crm = 8 ∨ crm = 9) ∧ op2 = 6) ∨
  (op0 = 3 ∧ op1 = 0 ∧ crn = 12 ∧ crm = 1 ∧ op2 = 0) ∨
  (op0 = 3 ∧ op1 = 1 ∧ crn = 0 ∧ crm = 0 ∧ (op2 = 0 ∨ op2 = 2)) ∨
  (op0 = 3 ∧ op1 = 0 ∧ crn = 5 ∧ crm = 4 ∧ op2 = 0) ∨
  (op0 = 2 ∧ op1 = 0 ∧ crn = 7 ∧ crm = 14 ∧ op2 = 6) ∨
  (op0 = 2 ∧ op1 = 3 ∧ crn = 0 ∧ (crm = 4 ∨ crm = 5) ∧ op2 = 0) ∨
  (op0 = 3 ∧ op1 = 4 ∧ crn = 12 ∧ crm = 11 ∧ op2 = 7) ∨
  (op0 = 3 ∧ op1 = 0 ∧ crn = 4 ∧ crm = 6 ∧ op2 = 0) ∨
  (op0 = 3 ∧ op1 = 4 ∧ crn = 1 ∧ crm = 1 ∧ op2 = 0) ∨
  (op0 = 3 ∧ op1 = 6 ∧ crn = 12 ∧ crm = 0 ∧ op2 = 2)

/-- Pure `SailM α` preserving `regs`, `mem`, `tags` on any `ExecW sX` state. -/
def PwW (sX : State) {α : Type} (m : SailM α) : Prop :=
  ∀ s, ExecW sX s →
    ∃ v t, m s = .ok v t ∧ t.regs = s.regs ∧ t.mem = s.mem ∧ t.tags = s.tags

/-- `SailME Unit Unit` preserving `ExecW sX` (either returns `()` or terminates in `ExecW`/`E`). -/
def GwME (W : Footprint) (sX : State) (E : State → Prop) (m : SailME Unit Unit) : Prop :=
  ∀ s, ExecW sX s → StepOK (ExecW sX) (Weak W sX) E (SailME.run m s)

/-- Linear sequential block on `ExecW sX`: always returns `()` preserving `ExecW sX`. -/
def EwME (sX : State) (m : SailME Unit Unit) : Prop :=
  ∀ s, ExecW sX s → ∃ t, m s = .ok (.ok ()) t ∧ ExecW sX t

end IsaWitness.ModelIface.Step.SysReg.Projected.WrapRead
