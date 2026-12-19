/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.MaddWord
import IsaWitness.Release.Export.InstructionFacts.TwoRun.MappedAlu

public section
namespace IsaWitness.Release.Export.InstructionFacts.TwoRun.AluWord
open Sail ArmFull IsaWitness.Std IsaWitness.Forms.Impl.Forms.Multiply
open IsaWitness.Release.TwoRun.AluWord
set_option autoImplicit false

export _root_.IsaWitness.Release.TwoRun.AluWord (aluWord_madd)

theorem maddWordInput : ∀ {real : Type} [SailReal real] [SailReal.Laws real],
    ∃ (I : State → Prop) (pub : List Loc) (_ : Nat → Prop) (R : State → Prop)
      (x : Madd.Fields),
      Loc.field .FeatureImpl ∈ pub ∧ Loc.field ._PC ∈ pub ∧ AluStepInv I x.Rd ∧
      (∃ s, I s ∧ R s) ∧
      ∀ s, R s → Register.SEE.get s.regs = -1 := by
  intros
  exact ⟨AluBase, [.field .FeatureImpl, .field ._PC], fun _ => True,
    fun s => Register.SEE.get s.regs = -1,
    ⟨0, 1, 31, 2, 0⟩, by simp, by simp, aluBase_stepInv _,
    ⟨IsaWitness.ModelIface.Step.Leak.L3A.Mapped.start, mappedAlu⟩, fun _ h => h⟩

end IsaWitness.Release.Export.InstructionFacts.TwoRun.AluWord
