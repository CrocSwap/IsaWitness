/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Export.TwoRun
public import IsaWitness.Release.Export.FormsStepDataProcImm
import IsaWitness.Release.Export.InstructionFacts.TwoRun.MappedAlu
import IsaWitness.ModelIface.Core.Export.RealCarrier
import IsaWitness.ModelIface.Core.Export.TwoRunFacts

public section
namespace IsaWitness.Release.Export.InstructionFacts.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.ModelIface
open IsaWitness.Forms.TwoRun IsaWitness.Forms.Impl
open IsaWitness.Release.TwoRun.AluWord
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (start)
open IsaWitness.Forms.Impl.Forms.Extract.Extr
set_option autoImplicit false
set_option maxRecDepth 20000

export _root_.IsaWitness.Forms.TwoRun (sextr_decode_pair)

/-- An occupied EXTR input with the private low source varied across runs. -/
theorem extrInput : ModelFacts.Model.LocFrame.Alg.Facts ∧ ∃ _er : Event → Event,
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
  let st (v : BitVec 64) : State :=
    { start with regs := IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 1 v start.regs }
  have ha (v : BitVec 64) : AluBase (st v) := (aluBase_stepInv 1).wx v start mappedAlu.1
  have ready (v : BitVec 64) : UserReady form (st v) :=
    (aluBase_stepInv 0).ready (by decide) rfl (ha v) mappedAlu.2
  have nb (v : BitVec 64) : NoBti (st v).regs := by
    intro s hs
    simp [btiFault, hs, (ha v).2.2.1]
  refine ⟨inferInstance, id, FormsStepDataProcImm.step_extr_data,
    [.field .FeatureImpl], fun _ => True, AluBase, List.mem_singleton_self _,
    (aluBase_stepInv 0).occ, (aluBase_stepInv 0).see _, R, inst,
    ⟨1, 1, 1, 1, 2, 0⟩, (aluBase_stepInv 0).wx, 0, st 0, st 2, ready 0, ready 2,
    ⟨?_, rfl, rfl, fun _ _ => rfl, nb 0, nb 2⟩, ha 0, ha 2⟩
  intro l hl
  obtain rfl := List.mem_singleton.mp hl
  rfl

end IsaWitness.Release.Export.InstructionFacts.TwoRun
