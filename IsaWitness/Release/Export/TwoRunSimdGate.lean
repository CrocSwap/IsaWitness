/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.Simd.SimdBank
public import IsaWitness.Cycle.Interface.S3.Hyp
public import IsaWitness.Cycle.Interface.SeeReset
import IsaWitness.ModelIface.Arch.Export.S4
import IsaWitness.Release.Export.CycleKeepsUser
import IsaWitness.Release.Export.SveV1Closed

/-! `Enabled` from the start of a cycle to the execution of its instruction. Fetch and decode write none of the control
registers that decide whether vector instructions may run (`controls`). -/
public section
namespace IsaWitness.Std.Simd
open Sail ArmFull
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Cycle.InstrFrame IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model
open IsaWitness.Release.Export IsaWitness.Release.Export.CycleKeepsUser
set_option autoImplicit false
attribute [local instance] SveV1Closed.modelFacts_Model_LocFrame_Restore
attribute [local instance] SveV1Closed.modelFacts_ForArch
attribute [local instance] SveV1Closed.modelFacts_Kit_Memory_Security
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_PropsWalk
attribute [local instance] SveV1Closed.arch_ArchFacts_Fetch_FetchWord
attribute [local instance] SveV1Closed.step_S3ExecSet
attribute [local instance] SveV1Closed.step_S3ExecChain
attribute [local instance] SveV1Closed.step_S3MemHelpers
attribute [local instance] SveV1Closed.arch_S3Fetch SveV1Closed.step_StepFacts

export IsaWitness.Release.Export.TwoRunSimdSteps (controls)

theorem Enabled.transport {s t : State} (h : Enabled s) (eq : Agree controls s.regs t.regs) : Enabled t :=
  (enabled_iff_access t).mpr (TwoRunSimdSteps.access_transport ((enabled_iff_access s).mp h) eq)

variable {s u sF : State} {canon inv : InventoryWitnesses} {c : Translate.Cfg}
  {acc : AccessDescriptor} {drawn : ArmFull.__InstrEnc × BitVec 32} {w : BitVec 32}

theorem reachControls (H : S3HypFullG canon inv (seeReset s) c acc)
    (r : ReachExec (seeReset s) sF u drawn w) : Agree controls s.regs u.regs :=
  agree_comp (agree_seeReset (by decide) s)
    (reachExec_agree (by decide +kernel) IsaWitness.Export.S4.s4_fetchInstr (fetchHyp_of_s3 H) r)

theorem Enabled.reach (h : Enabled s) (H : S3HypFullG canon inv (seeReset s) c acc)
    (r : ReachExec (seeReset s) sF u drawn w) : Enabled u :=
  h.transport (reachControls H r)

end IsaWitness.Std.Simd
end
