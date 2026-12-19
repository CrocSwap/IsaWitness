/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Instruction.Atomic.Synthetic.Run
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Core.Export.ModelFacts

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.Release.Instruction.Atomic
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (config)
namespace IsaWitness.Release.Instruction.Atomic.Synthetic
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1700000

private theorem firstRead {es : List Event} (h : (false, 0, 8) ∈ memAccesses es) :
    ∃ v k tag, Event.memRead 0 8 v k tag ∈ es := by
  obtain ⟨e, he, eq⟩ := List.mem_filterMap.mp h
  cases e <;> try cases eq
  exact ⟨_, _, _, he⟩

theorem readReceipt :
    ∃ ad m, AArch64_TranslateAddress 0#64 mappedCas true 1 st = .ok ad m ∧ IsFault ad = false ∧
      ∃ alt ∈ (translate config (memOf st) (accessOf mappedCas true) 0#64).alts,
        ∃ es, memAccesses es = accessesOf
          (translate config (memOf st) (accessOf mappedCas true) 0#64) alt.update ∧
          ∃ v k tag, Event.memRead 0 8 v k tag ∈ es := by
  obtain ⟨ad, m, run, alt, ha, evs, agree, _, log⟩ :=
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts.translateAddress
      (hMF := inferInstance) scope (.inl rfl) true 1
  obtain ⟨⟨a,g,p,ok⟩,_⟩ := leaf ha
  rw [ok] at agree
  obtain ⟨_, good, _⟩ := agree
  refine ⟨ad, m, run, ?_, alt, ha, evs, log, firstRead ?_⟩
  · unfold IsFault
    rw [good]
    rfl
  · rw [log, accessesOf.eq_def]
    apply List.mem_append_left
    apply List.mem_map.mpr
    refine ⟨0, ?_, rfl⟩
    rw [mem]
    decide +kernel

end IsaWitness.Release.Instruction.Atomic.Synthetic
