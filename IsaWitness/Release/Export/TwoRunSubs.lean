/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Export.TwoRun
public import IsaWitness.Release.Export.FormsStepDataProcRegA
import IsaWitness.Release.TwoRun.PrivateOperands
import IsaWitness.ModelIface.Core.Export.RealCarrier
import IsaWitness.ModelIface.Core.Export.TwoRunFacts

public section
namespace IsaWitness.Release.Export.InstructionFacts.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.ModelIface
open IsaWitness.Forms.TwoRun IsaWitness.Forms.Impl
set_option autoImplicit false
export _root_.IsaWitness.Forms.TwoRun (ssubsShift_decode_pair ssubsExtend_decode_pair)

open IsaWitness.Forms.Impl.Forms.AddSubShift.Subs in
theorem subsShiftInput : ModelFacts.Model.LocFrame.Alg.Facts ∧ ∃ _er : Event → Event,
    data.Step ∧ ∃ (pub : List Loc) (pubMem : Nat → Prop) (sinv : State → Prop),
    Loc.field .FeatureImpl ∈ pub ∧ SInvOccIndep sinv ∧
    (∀ s, sinv s → sinv { s with regs := Register.SEE.set form.seeIndex s.regs }) ∧
    ∃ real : Type, Exists fun [SailReal real] =>
      ∃ x : IsaWitness.Forms.Impl.Forms.AddSubShift.Fields,
      (∀ s, sinv s → sinv { s with
        regs :=
          IsaWitness.Forms.Impl.Forms.AddSubShift.writeResult true true x s.regs }) ∧
      ∃ (_pc : Int) (s t : State), UserReady form s ∧ UserReady form t ∧
        SLow ⟨aluLab pub pubMem, sinv⟩ s t := by
  obtain ⟨R, ⟨inst⟩⟩ := Core.Export.realCarrier
  obtain ⟨s, t, hs, ht, low, _⟩ := IsaWitness.Release.TwoRun.privateOperands form (by decide) rfl
  exact ⟨inferInstance, id, FormsStepDataProcRegA.step_subs_shift_data,
    [.field .FeatureImpl], fun _ => True, fun _ => True, List.mem_singleton_self _,
    fun _ _ h => h, fun _ h => h, R, inst, ⟨1, 0, 1, 0, 2, 31⟩,
    fun _ h => h, 0, s, t, hs, ht, low⟩

open IsaWitness.Forms.Impl.Forms.AddSubExtend.Subs in
theorem subsExtendInput : ModelFacts.Model.LocFrame.Alg.Facts ∧ ∃ _er : Event → Event,
    data.Step ∧ ∃ (pub : List Loc) (pubMem : Nat → Prop) (sinv : State → Prop),
    Loc.field .FeatureImpl ∈ pub ∧ SInvOccIndep sinv ∧
    (∀ s, sinv s → sinv { s with regs := Register.SEE.set form.seeIndex s.regs }) ∧
    ∃ real : Type, Exists fun [SailReal real] =>
      ∃ x : IsaWitness.Forms.Impl.Forms.AddSubExtend.Subs.Fields,
      (∀ s, sinv s → sinv { s with
        regs :=
          IsaWitness.Forms.Impl.Forms.AddSubExtend.writeResult true true (operands x) s.regs }) ∧
      ∃ (_pc : Int) (s t : State), UserReady form s ∧ UserReady form t ∧
        SLow ⟨aluLab pub pubMem, sinv⟩ s t := by
  obtain ⟨R, ⟨inst⟩⟩ := Core.Export.realCarrier
  obtain ⟨s, t, hs, ht, low, _⟩ := IsaWitness.Release.TwoRun.privateOperands form (by decide) rfl
  exact ⟨inferInstance, id, FormsStepDataProcRegA.step_subs_ext_data,
    [.field .FeatureImpl], fun _ => True, fun _ => True, List.mem_singleton_self _,
    fun _ _ h => h, fun _ h => h, R, inst, ⟨1, 1, 3, 4, 2, 0⟩,
    fun _ h => h, 0, s, t, hs, ht, low⟩

end IsaWitness.Release.Export.InstructionFacts.TwoRun
