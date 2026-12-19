/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Interface.S3El3Traps
public import IsaWitness.ModelIface.Arch.Interface.S3TakeExcSveSme
public import IsaWitness.ModelIface.Step.Interface.S3SysRegDispatch
public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Step.Cycle.Internal.SysReg.TrapReceipt

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Regime IsaWitness.Std.Exception
namespace IsaWitness.ModelIface.Step.Export.UserTrapAll
set_option autoImplicit false

public theorem trapEntry [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.Arch.S3El3Traps.Facts]
    [IsaWitness.ModelIface.Arch.S3TakeExcSveSme.Facts]
    (target : BitVec 2) (ec : Int) (s : State)
    (hec : ec = 0 ∨ ec = 7 ∨ ec = 24 ∨ ec = 25 ∨ ec = 29)
    (ready : CycleExecReady s) (upper : target ≠ EL0)
    (available : Regime.haveEL s.regs target = true) :
    ∃ mid rec, Drive.Same s mid ∧ rec.pavalid = false ∧
      (EntryLivenessKind rec.exceptype ∨ rec.exceptype = .Exception_SVEAccessTrap ∨
        rec.exceptype = .Exception_SMEAccessTrap) ∧
      AArch64_SystemAccessTrap target ec s =
        AArch64_TakeException target rec s.regs._PC 0 mid :=
  IsaWitness.ModelIface.Step.SysReg.TrapReceipt.trap_entry target ec s hec ready upper available

end IsaWitness.ModelIface.Step.Export.UserTrapAll
