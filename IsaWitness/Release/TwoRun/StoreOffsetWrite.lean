/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.StoreOffsetScope
import IsaWitness.Release.TwoRun.StorePlanExample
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

namespace Example

private theorem cfg8 : ∀ i : Fin 8, cfgAt initial (0#64 + BitVec.ofNat 64 i.val) = some config := by
  repeat' apply Fin.cases
  all_goals first | rfl | exact fun i => Fin.elim0 i

theorem write (D : AccessDescriptor) :
    ∃ t, offsetCall ex 0 (acc0 D) false st initial = .ok () t ∧
      t.regs = initial.regs := by
  obtain ⟨ps, hp, ho⟩ := plan8 (acc := acc0 D) (em.trans mem) cfg8 rfl
  have M : Mem.Store.MemPremises initial :=
    ⟨premises.lse2, premises.noMTE2, by decide +kernel⟩
  have A : ArchExport.Mem.Store.DataStoreAcc (acc0 D) :=
    ⟨.inl rfl, rfl, rfl, rfl, rfl, rfl⟩
  have L : runVal (BigEndian AccessType.AccessType_GPR) initial = some false := by decide +kernel
  unfold offsetCall pairCall
  exact Mem.Store.writePCallPlan (scope0 D) A M (.inl rfl) hp ho L rfl rfl rfl
    (by unfold Mem.Store.inQuantity16; decide +kernel) _

end Example
end
end IsaWitness.Release.TwoRun.Store
