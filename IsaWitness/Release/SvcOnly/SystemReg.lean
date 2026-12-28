/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.SvcOnly.SystemTrap
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.RegisterProjection
public import IsaWitness.Release.Export.SysProjected
public import IsaWitness.ModelIface.Step.Export.S3SysRegDispatch
public import IsaWitness.Release.Export.SysTerminal
public import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
public import IsaWitness.Release.Export.SveV1.Step

@[expose] public section
open IsaWitness.Release.Export.Faults (ErrorCallQ)
open IsaWitness.Release.Export.Proof.Effects (ErrorCalls TakenRegs)

open IsaWitness.Cycle.Proof.User.Faults
open IsaWitness.Release.Export.FormInventory
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Cycle.Proof.User IsaWitness.Release.Export.Proof IsaWitness.Cycle.Proof.User.Effects IsaWitness.Release.Export.Proof.Effects
open IsaWitness.ModelIface.Step.S3DcVa IsaWitness.ModelIface.Step.S3SysRegDispatch
open IsaWitness.Release.Export.FormInventory IsaWitness.Release.Export.Retry IsaWitness.Release.Export.Faults

open IsaWitness.Release.Export.SysErrorCalls

namespace IsaWitness.Release.Export.SvcOnly
set_option autoImplicit false
local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier

private theorem notImp {a c : Int}
    (h : SysGen.NotImpDefEnc (BitVec.ofInt 2 a) (BitVec.ofInt 4 c)) :
    ¬ ((a = 1 ∨ a = 3) ∧ (c = 11 ∨ c = 15)) := by
  rintro ⟨rfl | rfl, rfl | rfl⟩ <;> simp [SysGen.NotImpDefEnc] at h

/-- Projected read under the existing chip/OS configuration and encoding scope. -/
theorem sysRead_nonSvc {W : Footprint} {r : State}
    (gap : GapCtx fullInventory W r) (cfg : CfgScope r)
    {u : State} (hi : ExecInvW W r u) (a b c d e t : Int)
    (hq : ErrorCallQ u (.sys (.read a b c d e t))) :
    RunOK2 (ExecW r) (ExecW r) NonSvcExit
      ((Call.sys (.read a b c d e t)).run u) := by
  have ht : 0 ≤ t ∧ t ≤ 31 := hq.scope
  have enc : EncRange a b c d e := hq.2.2
  have extra : SysRWScopeNoEnc (.read a b c d e t) := hq.1.1.2
  exact systemStepOK (IsaWitness.ModelIface.Step.S3SysRegDispatch.Facts.sysRegRead_step trapAll_nonSvc (dispatchAtGap gap cfg) a b c d e t ht enc (notImp extra) hq.1.2 u hi)

/-- Projected write under the existing chip/OS configuration and encoding scope. -/
theorem sysWrite_nonSvc {W : Footprint} {r : State}
    (gap : GapCtx fullInventory W r) (cfg : CfgScope r)
    {u : State} (hi : ExecInvW W r u) (a b c d e t : Int)
    (hq : ErrorCallQ u (.sys (.write a b c d e t))) :
    RunOK2 (ExecW r) (ExecW r) NonSvcExit
      ((Call.sys (.write a b c d e t)).run u) := by
  have ht : 0 ≤ t ∧ t ≤ 31 := hq.scope
  have enc : EncRange a b c d e := hq.2.2
  have extra : SysRWScopeNoEnc (.write a b c d e t) := hq.1.1.2
  exact systemStepOK (IsaWitness.ModelIface.Step.S3SysRegDispatch.Facts.sysRegWrite_step trapAll_nonSvc (dispatchAtGap gap cfg) a b c d e t ht enc (notImp extra.1)
    extra.2.1 extra.2.2.1 extra.2.2.2 u hi)


end IsaWitness.Release.Export.SvcOnly
