/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.L6SysCensusRest
import IsaWitness.ModelIface.Arch.Export.L6EntryFlags
import IsaWitness.ModelIface.Arch.Export.L6EntryVlow
import IsaWitness.ModelIface.Step.Export.L6Bti
import IsaWitness.ModelIface.Step.Export.L6Sys
import IsaWitness.Release.Export.L6SysRegProjection
public import IsaWitness.Release.Export.L6SysProjected
public import IsaWitness.Release.Export.L6SysFormScope
public import IsaWitness.Release.Export.L6DispatchAtCall
import IsaWitness.Release.S3V2Wiring
import IsaWitness.Release.Export.SveV1.Step

public section
open IsaWitness.Std.Release IsaWitness.Cycle.Proof.L6
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Cycle.Proof.L6.L2 IsaWitness.Cycle.Proof.L6.L5B
open IsaWitness.Release.Export.L6Retry IsaWitness.Release.Export.L6Faults

namespace IsaWitness.Release.Export.L6SysErrorCalls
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

/-- The instruction's actual call arguments discharge the scoped ESB condition
at every reached form under the existing chip/OS scope at cycle start. -/
theorem sysErrorCallsReached {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s f x r : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}
    (start : L1CycleStartPremises357S fullInventory inv s c acc) (cfg : CfgScope s)
    (reach : ReachExec s f x drawn w) (form : ExecForm real inv w x r d cs) :
    let W := censusWritesFp d.witness
    (cs.prog real d.fields).CallArgs
      (fun u a => ErrorCallQ u a ∧ EsbRunR W x u a) (fun _ => True) ∧
    ErrorCalls (fun u a => ErrorCallQ u a ∧ EsbRunR W x u a)
      W [.sys, .userSys] x @PartTakenTerm := by
  have H := l1CycleStart357S_toS3HypFullG start
  exact ⟨sysFormArgs start reach form,
    sysErrorCallsScoped (formGapCtx H reach form).1 (cfgAtReach H reach cfg)⟩

local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := s3V2Leaves_of_remaining
open IsaWitness.Release.Export.L6SysCensusRest


/-- All six forms reaching the system dispatcher, using the existing chip/OS scope. -/
theorem systemSysActual {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s f x r : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}
    (start : L1CycleStartPremises357S fullInventory inv s c acc) (cfg : CfgScope s)
    (reach : ReachExec s f x drawn w) (form : ExecForm real inv w x r d cs)
    (mem : d.form ∈ systemSys) : L5C.ExactFormExit (cs.prog real d.fields) x r := by
  have H := l1CycleStart357S_toS3HypFullG start
  have args := scope357 (real := real) start f x r drawn w d cs reach form
  exact systemSys_exit H reach form args mem
    (sysAtCall (formGapCtx H reach form).1 (cfgAtReach H reach cfg))

end IsaWitness.Release.Export.L6SysErrorCalls
