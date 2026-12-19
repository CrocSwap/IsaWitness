/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.SturScope
import IsaWitness.Release.TwoRun.StorePlanExample
public import IsaWitness.Release.Instruction.Atomic.Synthetic.Ready
import IsaWitness.Release.Instruction.Atomic.Synthetic.Run
import IsaWitness.ModelIface.Arch.Export.WriteCallPlan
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

private theorem cfg8 : ∀ i : Fin 8,
    cfgAt (initial 0) (0#64 + BitVec.ofNat 64 i.val) = some config := by
  intro i
  refine IsaWitness.Std.Translate.Proof.cfgAt_some_of_regs (s := seen form (source 0)) ?_ (regs 0)
  revert i
  repeat' apply Fin.cases
  all_goals first | rfl | exact fun i => Fin.elim0 i

theorem write (D : AccessDescriptor) :
    ∃ t, sturCall ex 0 (acc0 0 D) (source 0) (initial 0) = .ok () t ∧
      t.regs = (initial 0).regs := by
  obtain ⟨ps, hp, ho⟩ := plan8 (acc := acc0 0 D) ((em 0).trans mem) cfg8 rfl
  have M : Mem.Store.MemPremises (initial 0) :=
    ⟨premises.lse2, premises.noMTE2, by decide +kernel⟩
  have A : ArchExport.Mem.Store.DataStoreAcc (acc0 0 D) :=
    ⟨.inl rfl, rfl, rfl, rfl, rfl, rfl⟩
  have L : runVal (BigEndian AccessType.AccessType_GPR) (initial 0) = some false :=
    by decide +kernel
  have hh := Mem.Store.writeCallPlan (scope0 0 D rfl rfl (.inl rfl)) A M
    (.inr (.inr (.inr (.inl rfl)))) hp ho L rfl rfl rfl
  have aux (w : BitVec (8 * 8)) :
      ∃ t, (Mem.Call.write 0 8 (acc0 0 D) w).run (initial 0) = .ok () t ∧
        t.regs = (initial 0).regs := by
    obtain ⟨t,h,g,_⟩ := hh w
    exact ⟨t,h,g⟩
  unfold sturCall
  exact aux _

end Single
end
end IsaWitness.Release.TwoRun.Store
