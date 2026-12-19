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
open IsaWitness.Forms.Impl.Forms.LogicalShift.Eor
set_option autoImplicit false
set_option maxRecDepth 20000

export _root_.IsaWitness.Forms.TwoRun (seorShift_decode_pair)

/-- An occupied EOR input with a private rotated register varied across runs. -/
theorem eorShiftInput : ModelFacts.Model.LocFrame.Alg.Facts ∧ ∃ _er : Event → Event,
    data.Step ∧ ∃ (pub : List Loc) (pubMem : Nat → Prop) (sinv : State → Prop),
    Loc.field .FeatureImpl ∈ pub ∧ SInvOccIndep sinv ∧
    (∀ s, sinv s → sinv { s with regs := Register.SEE.set form.seeIndex s.regs }) ∧
    ∃ real : Type, Exists fun [SailReal real] => ∃ x : Fields,
      (∀ v s, sinv s → sinv { s with
        regs :=
          IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 x.Rd v s.regs }) ∧
      ∃ (_pc : Int) (s t : State), UserReady form s ∧ UserReady form t ∧
        SLow ⟨aluLab pub pubMem, sinv⟩ s t := by
  obtain ⟨R, ⟨inst⟩⟩ := Core.Export.realCarrier
  obtain ⟨s, t, hs, ht, low, _⟩ := IsaWitness.Release.TwoRun.privateOperands form (by decide) rfl
  exact ⟨inferInstance, id, FormsStepDataProcRegA.step_eor_shift_data,
    [.field .FeatureImpl], fun _ => True, fun _ => True, List.mem_singleton_self _,
    fun _ _ h => h, fun _ h => h, R, inst, ⟨1, 3, 1, 63, 2, 0⟩,
    fun _ _ h => h, 0, s, t, hs, ht, low⟩

end IsaWitness.Release.Export.InstructionFacts.TwoRun
