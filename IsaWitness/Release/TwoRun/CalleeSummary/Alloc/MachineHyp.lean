/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.MachineAlias
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Holds
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Arch.Export.S4
import IsaWitness.ModelIface.Step.Export.C2

public section
namespace IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Machine
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle
open IsaWitness.Release.Export.SveV1Closed IsaWitness.Release.Export.CalleeSummary
set_option autoImplicit false
set_option maxRecDepth 20000
attribute [local instance] missingSysValid step_StepFacts arch_S3Fetch s3V2Top_Facts s3V2Top_Leaves

theorem outside : ¬ (summary Unit base).Region stA.regs.gpr[30] := by
  rintro ⟨k,hk,he⟩
  change 0x600000#64 = 0xaaaad5d50cc8#64 + BitVec.ofNat 64 (4*k) at he
  unfold warmLen at hk
  have h := congrArg BitVec.toNat he
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h
  omega

/-- Hyp satisfiable, NOT deployment-realistic (TBI0=1 on GB10)
This entry uses TBI0=0. It supplies no T3 deployment evidence. -/
theorem hyp {real : Type} [SailReal real] [SailReal.Laws real]
    (pre : (summary Unit base).Pre stA) :
    Hyp I0 rfl real invF (summary Unit base) stA := by
  refine EntryW11.hyp (base + entry) Example.SP Example.TLS Example.gpr
    (IsaWitness.Release.Export.Waypoint.mkMem ram b) ?_ rfl pre dataBacked outside
  exact entryFacts IsaWitness.Export.C2.cfgAtControlLocal
    IsaWitness.Export.S4.s4_fetchInstr Unit base

end IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Machine
