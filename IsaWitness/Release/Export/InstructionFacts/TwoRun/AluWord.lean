/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.MappedAlu

public section
namespace IsaWitness.Release.Export.InstructionFacts.TwoRun.AluWord
open Sail ArmFull IsaWitness.Std IsaWitness.Forms
open IsaWitness.Release.TwoRun.AluWord
set_option autoImplicit false

export _root_.IsaWitness.Release.TwoRun.AluWord
  (aluWord_add aluWord_sub aluWord_and aluWord_bic aluWord_orn aluWord_orr aluWord_ubfm)

theorem w_add : ∀ {real : Type} [SailReal real] [SailReal.Laws real],
    ∃ (I : State → Prop) (pub : List Loc) (_ : Nat → Prop) (R : State → Prop)
      (x : Impl.Forms.AddSubShift.Fields),
      Impl.Forms.AddSubShift.bad x = false ∧
      Loc.field .FeatureImpl ∈ pub ∧ Loc.field ._PC ∈ pub ∧ AluStepInv I x.Rd ∧
      ∀ s, R s → Register.SEE.get s.regs = -1 := by
  intros
  exact ⟨AluBase, [.field .FeatureImpl, .field ._PC], fun _ => True,
    fun s => s = IsaWitness.ModelIface.Step.Leak.L3A.Mapped.start,
    ⟨1, 0, 2, 0, 1, 0⟩, rfl, by simp, by simp, aluBase_stepInv _, fun _ h => h ▸ mappedAlu.2⟩

theorem w_and : ∀ {real : Type} [SailReal real] [SailReal.Laws real],
    ∃ (I : State → Prop) (pub : List Loc) (_ : Nat → Prop) (R : State → Prop)
      (x : Impl.Forms.LogicalShift.And.Fields),
      Impl.Forms.LogicalShift.bad (Impl.Forms.LogicalShift.And.operands x) = false ∧
      Loc.field .FeatureImpl ∈ pub ∧ Loc.field ._PC ∈ pub ∧ AluStepInv I x.Rd ∧
      ∀ s, R s → Register.SEE.get s.regs = -1 := by
  intros
  exact ⟨AluBase, [.field .FeatureImpl, .field ._PC], fun _ => True,
    fun s => s = IsaWitness.ModelIface.Step.Leak.L3A.Mapped.start,
    ⟨1, 0, 2, 0, 1, 0⟩, rfl, by simp, by simp, aluBase_stepInv _, fun _ h => h ▸ mappedAlu.2⟩

theorem w_bic : ∀ {real : Type} [SailReal real] [SailReal.Laws real],
    ∃ (I : State → Prop) (pub : List Loc) (_ : Nat → Prop) (R : State → Prop)
      (x : Impl.Forms.LogicalShift.Bic.Fields),
      Impl.Forms.LogicalShift.bad (Impl.Forms.LogicalShift.Bic.operands x) = false ∧
      Loc.field .FeatureImpl ∈ pub ∧ Loc.field ._PC ∈ pub ∧ AluStepInv I x.Rd ∧
      ∀ s, R s → Register.SEE.get s.regs = -1 := by
  intros
  exact ⟨AluBase, [.field .FeatureImpl, .field ._PC], fun _ => True,
    fun s => s = IsaWitness.ModelIface.Step.Leak.L3A.Mapped.start,
    ⟨1, 0, 2, 0, 1, 0⟩, rfl, by simp, by simp, aluBase_stepInv _, fun _ h => h ▸ mappedAlu.2⟩

theorem w_orn : ∀ {real : Type} [SailReal real] [SailReal.Laws real],
    ∃ (I : State → Prop) (pub : List Loc) (_ : Nat → Prop) (R : State → Prop)
      (x : Impl.Forms.LogicalShift.Orn.Fields),
      Impl.Forms.LogicalShift.bad (Impl.Forms.LogicalShift.Orn.operands x) = false ∧
      Loc.field .FeatureImpl ∈ pub ∧ Loc.field ._PC ∈ pub ∧ AluStepInv I x.Rd ∧
      ∀ s, R s → Register.SEE.get s.regs = -1 := by
  intros
  exact ⟨AluBase, [.field .FeatureImpl, .field ._PC], fun _ => True,
    fun s => s = IsaWitness.ModelIface.Step.Leak.L3A.Mapped.start,
    ⟨1, 0, 2, 0, 1, 0⟩, rfl, by simp, by simp, aluBase_stepInv _, fun _ h => h ▸ mappedAlu.2⟩

theorem w_orr : ∀ {real : Type} [SailReal real] [SailReal.Laws real],
    ∃ (I : State → Prop) (pub : List Loc) (_ : Nat → Prop) (R : State → Prop)
      (x : Impl.Forms.LogicalShift.Orr.Fields),
      Impl.Forms.LogicalShift.bad (Impl.Forms.LogicalShift.Orr.operands x) = false ∧
      Loc.field .FeatureImpl ∈ pub ∧ Loc.field ._PC ∈ pub ∧ AluStepInv I x.Rd ∧
      ∀ s, R s → Register.SEE.get s.regs = -1 := by
  intros
  exact ⟨AluBase, [.field .FeatureImpl, .field ._PC], fun _ => True,
    fun s => s = IsaWitness.ModelIface.Step.Leak.L3A.Mapped.start,
    ⟨1, 0, 2, 0, 1, 0⟩, rfl, by simp, by simp, aluBase_stepInv _, fun _ h => h ▸ mappedAlu.2⟩

theorem w_ubfm : ∀ {real : Type} [SailReal real] [SailReal.Laws real],
    ∃ (I : State → Prop) (pub : List Loc) (_ : Nat → Prop) (R : State → Prop)
      (x : Impl.Forms.MaskImmediate.Fields),
      Impl.Forms.Bitfield.wrongFields x = false ∧ (Impl.Forms.Bitfield.masks x).isSome = true ∧
      Loc.field .FeatureImpl ∈ pub ∧ Loc.field ._PC ∈ pub ∧ AluStepInv I x.Rd ∧
      ∀ s, R s → Register.SEE.get s.regs = -1 := by
  intros
  exact ⟨AluBase, [.field .FeatureImpl, .field ._PC], fun _ => True,
    fun s => s = IsaWitness.ModelIface.Step.Leak.L3A.Mapped.start,
    ⟨1, 1, 0, 31, 1, 0⟩, rfl, by decide +kernel, by simp, by simp,
    aluBase_stepInv _, fun _ h => h ▸ mappedAlu.2⟩

namespace AluStepInv
export _root_.IsaWitness.Release.TwoRun.AluWord.AluStepInv (and ready)
open IsaWitness.Std.TwoRun
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (start)

theorem joint : ∃ (I J : State → Prop) (d : BitVec 5), AluStepInv I d ∧ SInvOccIndep J ∧
    (∀ (v : Int) (s : State), J s → J { s with regs := Register.SEE.set v s.regs }) ∧
    (∀ (v : BitVec 64) (s : State), J s →
      J { s with regs := Impl.Forms.AddSubShift.writeX64 d v s.regs }) := by
  have h := aluBase_stepInv 1
  exact ⟨AluBase, AluBase, 1, h, h.occ, h.see, h.wx⟩

theorem readyInput : ∃ (I : State → Prop) (d : BitVec 5) (f : Form), AluStepInv I d ∧
    (-1 : Int) < f.seeIndex ∧ f.seeFloor = none ∧ ∃ s, I s ∧ Register.SEE.get s.regs = -1 :=
  ⟨AluBase, 1, Impl.Forms.AddSubShift.Add.form, aluBase_stepInv _, by decide, rfl,
    start, mappedAlu⟩

end AluStepInv

end IsaWitness.Release.Export.InstructionFacts.TwoRun.AluWord
