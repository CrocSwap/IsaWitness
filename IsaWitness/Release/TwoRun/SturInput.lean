/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.SturExample
import IsaWitness.Release.TwoRun.StoreOffsetScope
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
open IsaWitness.Forms.Impl.Forms.LoadStore.Stur
namespace IsaWitness.Release.TwoRun.Store
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 1700000
noncomputable section
namespace Single


theorem input (va : BitVec 64) (D : AccessDescriptor) (h : draw (sturStart (source va)) D) :
    SturInput ex (source va) D va (acc0 va D) := by
  have e : base ex.Rn (seen form (source va)) + offset ex = va := by
    change va + 8 + 0xfffffffffffffff8#64 = va
    rw [BitVec.add_assoc]
    exact BitVec.add_zero va
  refine ⟨?_, rfl, fun h => False.elim (by revert h; decide +kernel), h, e, rfl⟩
  exact ⟨ready.el0, ready.aarch64, ready.aa64el0,
    (by change Register.SEE.get st.regs < form.seeIndex; decide +kernel),
    (fun _ h => nomatch h), ready.noAArch32Above, ready.implementationParameters,
    ready.securityEncoding, (by
      obtain ⟨a,b,c,d,e,f,g,h,i,j⟩ := ready.census
      exact ⟨a,b,c,d,e,f,g,h,i,j⟩)⟩

theorem im (va : BitVec 64) : (initial va).mem = st.mem := by
  unfold initial sturState front sturStart
  split <;> simp only [Example.advMem, seen, source]

theorem em (va : BitVec 64) : memOf (initial va) = memOf st := by
  unfold memOf
  rw [im]

end Single
end
end IsaWitness.Release.TwoRun.Store
