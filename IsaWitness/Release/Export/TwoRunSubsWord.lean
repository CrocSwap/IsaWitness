/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.SubsWord
import IsaWitness.Release.Export.InstructionFacts.TwoRun.MappedAlu

public section
namespace IsaWitness.Release.Export.InstructionFacts.TwoRun.AluWord
open Sail ArmFull IsaWitness.Std IsaWitness.Forms IsaWitness.Std.TwoRun
open IsaWitness.Release.TwoRun.AluWord
set_option autoImplicit false

export _root_.IsaWitness.Release.TwoRun.AluWord (aluWord_subsShift aluWord_subsExtend)

theorem subsShiftWordInput : ∀ {real : Type} [SailReal real] [SailReal.Laws real],
    ∃ (I : State → Prop) (pub : List Loc) (_ : Nat → Prop) (R : State → Prop)
      (x : Impl.Forms.AddSubShift.Fields), Impl.Forms.AddSubShift.bad x = false ∧
      Loc.field .FeatureImpl ∈ pub ∧ Loc.field ._PC ∈ pub ∧ SInvOccIndep I ∧
      (∀ s, I s → I { s with
        regs :=
          Register.SEE.set Impl.Forms.AddSubShift.Subs.form.seeIndex s.regs }) ∧
      (∀ s, I s → I { s with regs := Impl.Forms.AddSubShift.writeResult true true x s.regs }) ∧
      (∀ s, I s → haltedAt s.regs = false) ∧
      (∃ s, I s ∧ R s) ∧
      ∀ s, R s → UserReady Impl.Forms.AddSubShift.Subs.form s ∧ s.regs.PSTATE.BTYPE = 0#2 := by
  intros
  refine ⟨fun s => haltedAt s.regs = false, [.field .FeatureImpl, .field ._PC], fun _ => True,
    fun s => s = IsaWitness.ModelIface.Step.Leak.L3A.Mapped.start,
    ⟨1, 0, 1, 0, 2, 31⟩, rfl, by simp, by simp, fun _ _ h => h, fun _ h => h, fun _ h => h,
    fun _ h => h, ⟨IsaWitness.ModelIface.Step.Leak.L3A.Mapped.start,
      (aluBase_stepInv 0).halt _ mappedAlu.1, rfl⟩, ?_⟩
  rintro _ rfl
  exact ⟨(aluBase_stepInv 0).ready (by decide) rfl mappedAlu.1 mappedAlu.2, mappedAlu.1.2.2.1⟩

theorem subsExtendWordInput : ∀ {real : Type} [SailReal real] [SailReal.Laws real],
    ∃ (I : State → Prop) (pub : List Loc) (_ : Nat → Prop) (R : State → Prop)
      (x : Impl.Forms.AddSubExtend.Subs.Fields),
        Impl.Forms.AddSubExtend.bad (Impl.Forms.AddSubExtend.Subs.operands x) = false ∧
      Loc.field .FeatureImpl ∈ pub ∧ Loc.field ._PC ∈ pub ∧ SInvOccIndep I ∧
      (∀ s, I s → I { s with
        regs :=
          Register.SEE.set Impl.Forms.AddSubExtend.Subs.form.seeIndex s.regs }) ∧
      (∀ s, I s → I { s with
        regs :=
          Impl.Forms.AddSubExtend.writeResult true true
          (Impl.Forms.AddSubExtend.Subs.operands x) s.regs }) ∧
      (∀ s, I s → haltedAt s.regs = false) ∧
      (∃ s, I s ∧ R s) ∧
      ∀ s, R s → UserReady Impl.Forms.AddSubExtend.Subs.form s ∧ s.regs.PSTATE.BTYPE = 0#2 := by
  intros
  refine ⟨fun s => haltedAt s.regs = false, [.field .FeatureImpl, .field ._PC], fun _ => True,
    fun s => s = IsaWitness.ModelIface.Step.Leak.L3A.Mapped.start,
    ⟨1, 1, 3, 4, 2, 0⟩, rfl, by simp, by simp, fun _ _ h => h, fun _ h => h, fun _ h => h,
    fun _ h => h, ⟨IsaWitness.ModelIface.Step.Leak.L3A.Mapped.start,
      (aluBase_stepInv 0).halt _ mappedAlu.1, rfl⟩, ?_⟩
  rintro _ rfl
  exact ⟨(aluBase_stepInv 0).ready (by decide) rfl mappedAlu.1 mappedAlu.2, mappedAlu.1.2.2.1⟩

end IsaWitness.Release.Export.InstructionFacts.TwoRun.AluWord
