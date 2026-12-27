/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Interface.TwoRun
public import IsaWitness.Cycle.Interface.InstrCycle
public import IsaWitness.Cycle.Interface.S3.Hyp
public import IsaWitness.Cycle.Interface.S3.V2
public import IsaWitness.Cycle.Interface.UserCycle
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Interface.Observation
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.CycleBody
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.CycleChoice
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.CycleDecRet
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.CycleFetchAt
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.CycleFetchPair
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.CycleFrame
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.CycleInstr
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.CyclePrologue
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.CyclePubEnd
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.CyclePubOK
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.DecodeNoErr
public import IsaWitness.Release.Export.TwoRunCycleLdpX
public import IsaWitness.Release.Export.TwoRunCycleTop
public import IsaWitness.Release.Export.TwoRunCycleTopNS
public import IsaWitness.Release.Export.TwoRunStepPairRDefs
public import IsaWitness.Release.Export.TwoRunWord

/-! # `Release.TwoRun.PubFilter`: GPR-only filters of `cyclePubE` (D2122 E-pub)

A card's per-step public set is `cyclePubE` plus `InGuardedPage` with some general-purpose registers
removed. `cyclePubOK_filterE`: every such filter meets the instruction step's per-location
premises (`CyclePubOK`). -/

@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.TwoRun
namespace IsaWitness.Release.TwoRun.PubFilter
set_option autoImplicit false

theorem nongpr_req :
    (∀ l ∈ IsaWitness.ModelIface.Step.TwoRun.endReads, ∀ i, l ≠ Loc.gpr i) ∧
    (∀ l ∈ IsaWitness.ModelIface.Step.TwoRun.ssReads, ∀ i, l ≠ Loc.gpr i) := by
  decide

/-- E-pub: a filter that drops only general-purpose registers keeps `CyclePubOK`. -/
theorem cyclePubOK_filterE (kp : Loc → Bool) (hk : ∀ l, kp l = false → ∃ i, l = .gpr i) :
    CyclePubOK ((cyclePubE ++ [Loc.bBool .InGuardedPage]).filter kp) := by
  have E := cyclePubOK_cyclePubE
  have src : ∀ {l}, l ∈ (cyclePubE ++ [Loc.bBool .InGuardedPage]).filter kp →
      l ∈ cyclePubE ∨ l = Loc.bBool .InGuardedPage := by
    intro l hl
    have := (List.mem_filter.mp hl).1
    simpa using this
  have kp' : ∀ {l}, l ∈ cyclePubE → (∀ i, l ≠ .gpr i) →
      l ∈ (cyclePubE ++ [Loc.bBool .InGuardedPage]).filter kp := fun {l} hl hn =>
    List.mem_filter.mpr ⟨List.mem_append_left _ hl, by
      cases h : kp l with
      | true => rfl
      | false => obtain ⟨i, rfl⟩ := hk l h; exact absurd rfl (hn i)⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l hl; rcases src hl with h | rfl
    · exact E.no l h
    · decide
  · intro l hl; rcases src hl with h | rfl
    · exact E.fpA l h
    · decide
  · intro l hl; rcases src hl with h | rfl
    · exact E.amb l h
    · decide
  · intro l hl; rcases src hl with h | rfl
    · exact E.cond l h
    · decide
  · intro l hl; rcases src hl with h | rfl
    · exact E.rest l h
    · decide
  · intro l hl; rcases src hl with h | rfl
    · exact E.vlow l h
    · decide
  · intro l hl; rcases src hl with h | rfl
    · exact E.fpE l h
    · decide
  · exact kp' E.pc (by intro i h; cases h)
  · intro l hl; exact kp' (E.reads l hl) (nongpr_req.1 l hl)
  · intro l hl; exact kp' (E.en l hl) (nongpr_req.2 l hl)
  · exact kp' E.ss (by intro i h; cases h)

end IsaWitness.Release.TwoRun.PubFilter
