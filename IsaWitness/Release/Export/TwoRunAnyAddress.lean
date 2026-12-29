/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Export.WriteCallPlan
public import IsaWitness.Release.Export.TwoRunWriteReadyNormal
public import IsaWitness.Release.Export.WriteEntry
public import IsaWitness.ModelIface.Arch.Export.UserWritePlanMem
public import IsaWitness.Release.Export.KitStoreUGpr
public import IsaWitness.Release.Export.KitStoreFrame
public import IsaWitness.Release.Export.WriteReadyView

/-! A store of ordinary registers at an address that need not be a multiple of its size, in ordinary (Normal) memory: which bytes it writes, and that no other
byte that the program can read changes. Both under the condition that the page tables lie apart from what the program can read and from the written bytes,
and that no other address leads to the same bytes. Nothing is said about whether another processor can see the store half done. -/

@[expose] public noncomputable section
namespace IsaWitness.Release.Export.TwoRunAnyAddress
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Mem.Store
open IsaWitness.Release.Export.KitMem
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 16000

theorem writeCallNormal [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreLocal.Facts]
    {s : State} {va : BitVec 64} {acc : ArmFull.AccessDescriptor} {n : Nat}
    (hW : Leak.WriteReady s va acc n false false)
    (hgpr : acc.acctype = .AccessType_GPR)
    (hplain : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (w : BitVec (n * 8)) :
    ∃ t, (Mem.Call.write va n acc w).run s = .ok () t ∧ PlannedWritePost s va n w t := by
  obtain ⟨C, plan, I, A, M, size, -, scope, eq, ok, little, -, -, low⟩ := hW
  obtain ⟨t, run1, regs, -⟩ := writeCallPlanAnyAlign I A M size scope eq ok little hgpr hplain w
  refine ⟨t, run1, regs, fun _ hna => ?_⟩
  obtain ⟨alias, tables, updates⟩ := hna
  have cfg : ∀ i < n, cfgAt s (va + BitVec.ofNat 64 i) = some C := fun i hi => (scope i hi).cfg
  have entry (p) (hp : p ∈ plan) : ∃ j < n, p = plan[j]! := by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
    have len := Leak.PlanProof.write_length eq
    exact ⟨j, by omega, by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl⟩
  have view (j : Nat) (hj : j < n) := Leak.TypedMem.Recovered.entryView eq cfg hj
  have away : ∀ p ∈ plan, ∀ y c ac, cfgAt s y = some c →
      ∀ d ∈ (translate c (memOf s) ac y).reads, ∀ i < 8, p.1 ≠ d + i := by
    intro p hp y c ac hc d hd i hi he
    obtain ⟨j, hj, rfl⟩ := entry p hp
    exact tables j hj _ (view j hj).1 y c ac hc d hd ⟨by omega, by omega⟩
  obtain ⟨u, run2, _, written, frame⟩ :=
    writeCallViewAnyAlign I A M size scope eq ok little hgpr hplain low away w
  rw [run1] at run2
  cases run2
  refine ⟨fun x hx outside => frame x hx ?_, fun j hj => written j hj (view j hj).1⟩
  intro pa hpa
  constructor
  · intro p hp same
    obtain ⟨j, hj, rfl⟩ := entry p hp
    exact outside (alias x hx j hj _ (view j hj).1 (by rw [same]; exact hpa))
  · intro u hu
    obtain ⟨p, hp, e⟩ := List.mem_filterMap.mp hu
    obtain ⟨j, hj, rfl⟩ := entry p hp
    exact updates x pa hx hpa j hj C ⟨false,true,false,true⟩ (cfg j hj) u.addr ((view j hj).2.2 u e)

end IsaWitness.Release.Export.TwoRunAnyAddress
end
