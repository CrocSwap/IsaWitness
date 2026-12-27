/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.Assumptions.PremisesFacts
public import IsaWitness.Release.Export.SysCensusRest
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Arch.Export.UserEntryVlow
import IsaWitness.ModelIface.Step.Export.UserBti
import IsaWitness.ModelIface.Step.Export.UserSys
import IsaWitness.Release.Export.SysRegProjection
public import IsaWitness.Release.Export.SysProjected
public import IsaWitness.Release.Export.ClassCycle
public import IsaWitness.Release.Export.UserSysProjection
public import IsaWitness.Release.Export.DispatchAtCall
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
import IsaWitness.Release.Export.SveV1.Step

open IsaWitness.Release.Export.Faults (ErrorCallQ)
open IsaWitness.Release.Export.Proof.Effects (ErrorCalls)
public section
open IsaWitness.Release
open IsaWitness.Release.Export.Assumptions
open IsaWitness.Release.Export.FormInventory
open IsaWitness.Std.Release IsaWitness.Cycle.Proof.User IsaWitness.Release.Export.Proof
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Cycle.Proof.User.Effects IsaWitness.Release.Export.Proof.Effects IsaWitness.Release.Export.Proof.Faults
open IsaWitness.Release.Export.FormInventory IsaWitness.Release.Export.Retry IsaWitness.Release.Export.Faults

namespace IsaWitness.Release.Export.SysErrorCalls
set_option autoImplicit false
local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  s3V2Facts_of_remaining fullInstance rfl

private theorem combine {W : Footprint} {r : State} (gap : GapCtx fullInventory W r)
    (sys : ErrorCalls @ErrorCallQ W [.sys, .sysInstr128] r @PartTakenTerm) :
    ErrorCalls (fun u a => ErrorCallQ u a ∧ EsbRunR W r u a)
      W [.sys, .userSys] r @PartTakenTerm := by
  intro α a u hk hi q
  rcases List.mem_cons.mp hk with h | h
  · exact sys a u (List.mem_cons.mpr (.inl h)) hi q.1
  · exact userSysScoped gap a u h hi q

/-- D1233. Both system families at the existing chip/OS scope. The decoded ESB
restriction applies only when the call requests the ESB hint. -/
theorem sysErrorCallsScoped {W : Footprint} {r : State}
    (gap : GapCtx fullInventory W r) (cfg : CfgScope r) :
    ErrorCalls (fun u a => ErrorCallQ u a ∧ EsbRunR W r u a)
      W [.sys, .userSys] r @PartTakenTerm :=
  combine gap (sysAtCall gap cfg)

/-- With the ESB configuration and disjoint footprint fixed in the environment,
the call argument predicate is exactly ErrorCallQ. The chip/OS scope is unchanged. -/
theorem sysErrorCallsClosed {W : Footprint} {r : State}
    (gap : GapCtx fullInventory W r) (cfg : CfgScope r)
    (esb : EsbCallFacts r.regs) (avoid : EsbAvoid W) :
    ErrorCalls @ErrorCallQ W [.sys, .userSys] r @PartTakenTerm :=
  fun a u hk hi q => sysErrorCallsScoped gap cfg a u hk hi ⟨q, .inr ⟨esb, avoid⟩⟩

local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := s3V2Leaves_of_remaining
open IsaWitness.Release.Export.SysCensusRest

end IsaWitness.Release.Export.SysErrorCalls
