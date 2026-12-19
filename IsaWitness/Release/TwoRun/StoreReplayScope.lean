/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.StoreReplayDefs
import IsaWitness.Release.TwoRun.StorePreScope
import IsaWitness.Release.TwoRun.StoreOffsetScope
import IsaWitness.Release.TwoRun.StorePairOp
import IsaWitness.ModelIface.Step.Export.TwoRunSeeReset
import IsaWitness.Release.Export.SveV1.Step
public import IsaWitness.Release.Instruction.Atomic.Synthetic.Ready
import IsaWitness.Release.Instruction.Atomic.Synthetic.Run
import IsaWitness.ModelIface.Arch.Export.WritePCallPlan
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd

public section
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (config)
open IsaWitness.Release.Instruction.Atomic.Synthetic
open IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset
namespace IsaWitness.Release.TwoRun.Store
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 1700000
noncomputable section

namespace Replay
open Single (source)
open IsaWitness.ModelIface.Step.TwoRun.SeeIndep
attribute [local instance] IsaWitness.Std.SveV1.stepSupplier


theorem input (D : AccessDescriptor) (h : draw (pairStart (seen form (source 0))) D) :
    OffsetInput ex (source 0) D 0 (acc0 D) false := by
  refine ⟨?_, by decide +kernel, fun h => False.elim (by revert h; decide +kernel),
    premises.lse2, h, by decide +kernel, rfl, by decide +kernel⟩
  obtain ⟨a,b,c,d,e,f,g,h,i,j⟩ := ready.census
  exact ⟨ready.el0, ready.aarch64, ready.aa64el0, by decide +kernel,
    (fun _ h => nomatch h), ready.noAArch32Above, ready.implementationParameters,
    ready.securityEncoding, ⟨a,b,c,d,e,f,g,h,i,j⟩⟩

theorem regs : initial.regs = (seen form (source 0)).regs := by
  simp only [initial, offsetState, pairState, pairStart, advRegs, frontRegs]

theorem im : initial.mem = st.mem := by
  unfold initial offsetState pairState front pairStart
  split <;> simp only [Example.advMem, seen, source]

theorem scope0 (D : AccessDescriptor) : InScope initial 0 (acc0 D) config := by
  have scope := Pre.sourceScope form D
  have eq : acc0 D = Single.acc0 0 D := rfl
  rw [eq]
  exact IsaWitness.Std.Translate.Proof.inScope_same_regs_mem scope regs
    (by simp only [im,seen,source])

end Replay
end
end IsaWitness.Release.TwoRun.Store
