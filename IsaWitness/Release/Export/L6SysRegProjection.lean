/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.L6SysProjected
import IsaWitness.ModelIface.Step.Export.L6SysRegDispatch
public import IsaWitness.Release.Export.L6SysTerminal
import IsaWitness.Release.S3V2Wiring
import IsaWitness.Release.Export.SveV1.Step

public section
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Cycle.Proof.L6 IsaWitness.Cycle.Proof.L6.L2 IsaWitness.Cycle.Proof.L6.L5B
open IsaWitness.ModelIface.Step.S3DcVa IsaWitness.ModelIface.Step.S3SysRegDispatch
open IsaWitness.Release.Export.L6Retry IsaWitness.Release.Export.L6Faults

open IsaWitness.Export.L6SysRegDispatch

namespace IsaWitness.Release.Export.L6SysErrorCalls
set_option autoImplicit false
local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier

private theorem notImp {a c : Int}
    (h : SysGen.NotImpDefEnc (BitVec.ofInt 2 a) (BitVec.ofInt 4 c)) :
    ¬ ((a = 1 ∨ a = 3) ∧ (c = 11 ∨ c = 15)) := by
  rintro ⟨rfl | rfl, rfl | rfl⟩ <;> simp [SysGen.NotImpDefEnc] at h

/-- Projected read under the existing chip/OS configuration and encoding scope. -/
theorem read_errorOK {W : Footprint} {r : State}
    (gap : GapCtx fullInventory W r) (cfg : CfgScope r)
    {u : State} (hi : ExecInvP W r u) (a b c d e t : Int)
    (hq : ErrorCallQ u (.sys (.read a b c d e t))) :
    RunOK2 (fun _ => True) (fun v => projRegs v = projRegs r) (TakenRegs r)
      ((Call.sys (.read a b c d e t)).run u) := by
  have ht : 0 ≤ t ∧ t ≤ 31 := hq.scope
  have enc : EncRange a b c d e := hq.2.2
  have extra : SysRWScopeNoEnc (.read a b c d e t) := hq.1.1.2
  refine terminalDispatch gap cfg hi (AArch64_SysRegRead a b c d e t) ?_
  intro trap inv
  exact sysRegRead_step trap inv a b c d e t ht enc (notImp extra) hq.1.2

/-- Projected write under the existing chip/OS configuration and encoding scope. -/
theorem write_errorOK {W : Footprint} {r : State}
    (gap : GapCtx fullInventory W r) (cfg : CfgScope r)
    {u : State} (hi : ExecInvP W r u) (a b c d e t : Int)
    (hq : ErrorCallQ u (.sys (.write a b c d e t))) :
    RunOK2 (fun _ => True) (fun v => projRegs v = projRegs r) (TakenRegs r)
      ((Call.sys (.write a b c d e t)).run u) := by
  have ht : 0 ≤ t ∧ t ≤ 31 := hq.scope
  have enc : EncRange a b c d e := hq.2.2
  have extra : SysRWScopeNoEnc (.write a b c d e t) := hq.1.1.2
  refine terminalDispatch gap cfg hi (AArch64_SysRegWrite a b c d e t) ?_
  intro trap inv
  exact sysRegWrite_step trap inv a b c d e t ht enc (notImp extra.1)
    extra.2.1 extra.2.2.1 extra.2.2.2

/-- Error projection for all system dispatchers under the existing chip/OS scope. -/
theorem sysAtCall {W : Footprint} {r : State}
    (gap : GapCtx fullInventory W r) (cfg : CfgScope r) :
    ErrorCalls @ErrorCallQ W [.sys, .sysInstr128] r @PartTakenTerm :=
  sysProjected gap (read_errorOK gap cfg) (write_errorOK gap cfg)

end IsaWitness.Release.Export.L6SysErrorCalls
