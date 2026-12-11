/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Agreement.Internal.ExceptionSErrorAgreement
import all IsaWitness.Std.UserView.Agreement.Internal.ExceptionSErrorAgreement
public import IsaWitness.Std.Kit.Tools.NoUser
import all IsaWitness.Std.Kit.Tools.NoUser

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Tools.NoUser
namespace IsaWitness.Std.UserView.ExceptionSErrorAgreement
set_option maxRecDepth 12000

source_no_user pending32_noUser : AArch32_PendingUnmaskedPhysicalInterrupts ()
source_no_user usingAArch32_noUser : UsingAArch32 ()
source_no_user pending64_noUser : fun (mask : BitVec 3) => AArch64_PendingUnmaskedPhysicalInterrupts mask

/-- The pinned interrupt polls clear the physical SError bit in both execution
modes. The survey can therefore return without any architectural throw. -/
theorem physicalSError_noUser (iesb : Bool) :
    NoUser (TakeUnmaskedPhysicalSErrorInterrupts iesb) := by
  rw [physicalSErrorExact]
  refine nu_bind _ _ usingAArch32_noUser (fun a => ?_)
  cases a
  · simp only [Bool.false_eq_true, ite_false]
    refine nu_bind (readReg Register.PSTATE : SailM _) _ (nu_ok _ (fun s => ⟨_, s, rfl⟩)) (fun a => ?_)
    refine nu_bind (readReg Register.PSTATE : SailM _) _ (nu_ok _ (fun s => ⟨_, s, rfl⟩)) (fun i => ?_)
    refine nu_bind (readReg Register.PSTATE : SailM _) _ (nu_ok _ (fun s => ⟨_, s, rfl⟩)) (fun f => ?_)
    exact nu_bind _ _ (pending64_noUser (a.A +++ (i.I +++ f.F))) (fun _ => nu_pure ())
  · simp only [ite_true]
    exact nu_bind _ _ pending32_noUser (fun _ => nu_pure ())

end IsaWitness.Std.UserView.ExceptionSErrorAgreement
end
