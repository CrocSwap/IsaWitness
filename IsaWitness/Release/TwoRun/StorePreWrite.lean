/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.StorePreScope
import IsaWitness.Release.TwoRun.SturScope
import IsaWitness.Release.TwoRun.StorePairOp
import IsaWitness.ModelIface.Step.Export.TwoRunSeeReset
import IsaWitness.Release.Export.SveV1.Step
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
open IsaWitness.Forms.Impl.Forms.LoadStore.StpPre
namespace IsaWitness.Release.TwoRun.Store
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 1700000
noncomputable section

namespace Pre
open Single (source)
open IsaWitness.ModelIface.Step.TwoRun.SeeIndep
attribute [local instance] IsaWitness.Std.SveV1.stepSupplier


private theorem cfg8 : ∀ i : Fin 8, cfgAt initial (0#64 + BitVec.ofNat 64 i.val) = some config := by
  intro i
  refine IsaWitness.Std.Translate.Proof.cfgAt_some_of_regs ?_ regs
  revert i
  repeat' apply Fin.cases
  all_goals first | rfl | exact fun i => Fin.elim0 i

theorem write (D : AccessDescriptor) :
    ∃ t, preCall ex 0 (acc0 D) false (source 0) initial = .ok () t ∧
      t.regs = initial.regs := by
  have em : memOf initial = memOf st := by unfold memOf; rw [im]
  obtain ⟨ps, hp, ho⟩ := plan8 (acc := acc0 D) (em.trans mem) cfg8 rfl
  have M : Mem.Store.MemPremises initial :=
    ⟨premises.lse2, premises.noMTE2, by decide +kernel⟩
  have A : ArchExport.Mem.Store.DataStoreAcc (acc0 D) :=
    ⟨.inl rfl, rfl, rfl, rfl, rfl, rfl⟩
  have L : runVal (BigEndian AccessType.AccessType_GPR) initial = some false := by decide +kernel
  unfold preCall pairCall
  exact Mem.Store.writePCallPlan (scope0 D) A M (.inl rfl) hp ho L rfl rfl rfl
    (by unfold Mem.Store.inQuantity16; decide +kernel) _
end Pre
end
end IsaWitness.Release.TwoRun.Store
