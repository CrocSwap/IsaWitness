/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.L3A.MappedRun.Defs
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.L3A.MappedScope
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StoreOrd

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.Translate IsaWitness.Std.UserView IsaWitness.Chip IsaWitness.Chip.GB10
namespace IsaWitness.ModelIface.Step.Leak.L3A.Mapped
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

open IsaWitness.Std.Mem.Store

theorem mapped_run [IsaWitness.ModelIface.ModelFacts.ForArch]
    [h : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreOrd.Facts] :
    ∃ t, (Mem.Call.writePO 0#64 8 storeAcc false false 0).run start = .ok () t ∧
      StorePost start result config.ee 8 0 t := by
  have ok : ∀ alt ∈ result.alts, ∃ pa a g p, alt.outcome = .ok pa a g p ∧
      (∀ i < 8, isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56 := by
    intro alt ha
    obtain ⟨a, g, p, e⟩ := (store_ok ha).1
    refine ⟨0x20000, a, g, p, e, ?_, by decide⟩
    intro i hi
    have z : (0x20000 + i) >>> 16 = 2 := by rw [Nat.shiftRight_eq_div_pow]; omega
    unfold isMMIO
    rw [z]
    decide
  obtain ⟨_, t, run, post⟩ := h.memSet2_alignedTransfer_run (n := 8) false false 0
    store_scope (.inl rfl) (by decide +kernel) memory (by decide) (by decide)
    (by unfold inQuantity16; decide) (by simp) little ok rfl
  exact ⟨t, run, post⟩

end IsaWitness.ModelIface.Step.Leak.L3A.Mapped
