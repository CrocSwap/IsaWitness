/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.MachineAlias
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Holds
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Arch.Export.S4
import IsaWitness.ModelIface.Step.Export.C2
/-! `Hyp (summary Unit base)` at `stA` from its `Pre` (C3 N-W1, as C2's `Alloc.MachineHyp`).
Hyp satisfiable, NOT deployment-realistic (TBI0=1 on GB10). -/
public section
namespace IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Machine
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle
open IsaWitness.Release.Export.SveV1Closed IsaWitness.Release.Export.CalleeSummary
open IsaWitness.Release.TwoRun.CalleeSummary.Alloc (invF)
set_option autoImplicit false
set_option maxRecDepth 20000
attribute [local instance] missingSysValid step_StepFacts arch_S3Fetch s3V2Top_Facts s3V2Top_Leaves

private theorem away : ∀ k < fastLen,
    ¬ (0x800000#64 : BitVec 64) = 0x10000000#64 + (entry + BitVec.ofNat 64 (4 * idx k)) := by
  decide +kernel

/-- The return address `LR = 0x800000` is outside both code images' trace PCs. -/
theorem outside : ¬ (summary Unit base).Region stA.regs.gpr[30] := by
  rintro ⟨k,hk,he⟩
  exact away k hk he

/-- Hyp satisfiable, NOT deployment-realistic (TBI0=1 on GB10).
This entry uses TBI0=0. It supplies no T3 deployment evidence. -/
theorem hyp {real : Type} [SailReal real] [SailReal.Laws real]
    (pre : (summary Unit base).Pre stA) :
    Hyp I0 rfl real invF (summary Unit base) stA := by
  refine EntryW11.hyp (base + entry) Example.SP Example.TLS Example.gpr
    (IsaWitness.Release.Export.Waypoint.mkMem ram b) ?_ rfl pre dataBacked outside
  exact entryFacts IsaWitness.Export.C2.cfgAtControlLocal
    IsaWitness.Export.S4.s4_fetchInstr Unit base

end IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Machine
