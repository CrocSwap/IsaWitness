/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.MappedAlu

public section
namespace IsaWitness.Release.Export.InstructionFacts.TwoRun.DecodeNoErrAlu
open Sail ArmFull IsaWitness.Forms.Impl
open IsaWitness.Std (State UserReady btiFault)
open IsaWitness.Release.TwoRun IsaWitness.Release.TwoRun.AluWord
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (start)
set_option autoImplicit false

export _root_.IsaWitness.Release.TwoRun (addShift_decode_ok)

theorem addInput : ∀ {real : Type} [SailReal real] [SailReal.Laws real],
    ∃ x : Forms.AddSubShift.Fields,
      Forms.AddSubShift.bad x = false ∧
      ∃ (_ : Int) (s : State), UserReady Forms.AddSubShift.Add.form s ∧
        ∀ t : State, t.regs = Register.SEE.set Forms.AddSubShift.Add.form.seeIndex s.regs →
          btiFault t = false := by
  intros
  exact ⟨⟨1, 0, 2, 0, 1, 0⟩, rfl, 0, start,
    (aluBase_stepInv 0).ready (by decide) rfl mappedAlu.1 mappedAlu.2,
    btiFault_of_btype mappedAlu.1.2.2.1⟩

export _root_.IsaWitness.Release.TwoRun (subShift_decode_ok)

theorem subInput : ∀ {real : Type} [SailReal real] [SailReal.Laws real],
    ∃ x : Forms.AddSubShift.Fields,
      Forms.AddSubShift.bad x = false ∧
      ∃ (_ : Int) (s : State), UserReady Forms.AddSubShift.Sub.form s ∧
        ∀ t : State, t.regs = Register.SEE.set Forms.AddSubShift.Sub.form.seeIndex s.regs →
          btiFault t = false := by
  intros
  exact ⟨⟨1, 0, 2, 0, 1, 0⟩, rfl, 0, start,
    (aluBase_stepInv 0).ready (by decide) rfl mappedAlu.1 mappedAlu.2,
    btiFault_of_btype mappedAlu.1.2.2.1⟩

export _root_.IsaWitness.Release.TwoRun (andShift_decode_ok)

theorem andInput : ∀ {real : Type} [SailReal real] [SailReal.Laws real],
    ∃ x : Forms.LogicalShift.And.Fields,
      Forms.LogicalShift.bad (Forms.LogicalShift.And.operands x) = false ∧
      ∃ (_ : Int) (s : State), UserReady Forms.LogicalShift.And.form s ∧
        ∀ t : State, t.regs = Register.SEE.set Forms.LogicalShift.And.form.seeIndex s.regs →
          btiFault t = false := by
  intros
  exact ⟨⟨1, 0, 2, 0, 1, 0⟩, rfl, 0, start,
    (aluBase_stepInv 0).ready (by decide) rfl mappedAlu.1 mappedAlu.2,
    btiFault_of_btype mappedAlu.1.2.2.1⟩

export _root_.IsaWitness.Release.TwoRun (bicShift_decode_ok)

theorem bicInput : ∀ {real : Type} [SailReal real] [SailReal.Laws real],
    ∃ x : Forms.LogicalShift.Bic.Fields,
      Forms.LogicalShift.bad (Forms.LogicalShift.Bic.operands x) = false ∧
      ∃ (_ : Int) (s : State), UserReady Forms.LogicalShift.Bic.form s ∧
        ∀ t : State, t.regs = Register.SEE.set Forms.LogicalShift.Bic.form.seeIndex s.regs →
          btiFault t = false := by
  intros
  exact ⟨⟨1, 0, 2, 0, 1, 0⟩, rfl, 0, start,
    (aluBase_stepInv 0).ready (by decide) rfl mappedAlu.1 mappedAlu.2,
    btiFault_of_btype mappedAlu.1.2.2.1⟩

export _root_.IsaWitness.Release.TwoRun (ornShift_decode_ok)

theorem ornInput : ∀ {real : Type} [SailReal real] [SailReal.Laws real],
    ∃ x : Forms.LogicalShift.Orn.Fields,
      Forms.LogicalShift.bad (Forms.LogicalShift.Orn.operands x) = false ∧
      ∃ (_ : Int) (s : State), UserReady Forms.LogicalShift.Orn.form s ∧
        ∀ t : State, t.regs = Register.SEE.set Forms.LogicalShift.Orn.form.seeIndex s.regs →
          btiFault t = false := by
  intros
  exact ⟨⟨1, 0, 2, 0, 1, 0⟩, rfl, 0, start,
    (aluBase_stepInv 0).ready (by decide) rfl mappedAlu.1 mappedAlu.2,
    btiFault_of_btype mappedAlu.1.2.2.1⟩

export _root_.IsaWitness.Release.TwoRun (orrShift_decode_ok)

theorem orrInput : ∀ {real : Type} [SailReal real] [SailReal.Laws real],
    ∃ x : Forms.LogicalShift.Orr.Fields,
      Forms.LogicalShift.bad (Forms.LogicalShift.Orr.operands x) = false ∧
      ∃ (_ : Int) (s : State), UserReady Forms.LogicalShift.Orr.form s ∧
        ∀ t : State, t.regs = Register.SEE.set Forms.LogicalShift.Orr.form.seeIndex s.regs →
          btiFault t = false := by
  intros
  exact ⟨⟨1, 0, 2, 0, 1, 0⟩, rfl, 0, start,
    (aluBase_stepInv 0).ready (by decide) rfl mappedAlu.1 mappedAlu.2,
    btiFault_of_btype mappedAlu.1.2.2.1⟩

export _root_.IsaWitness.Release.TwoRun (ubfm_decode_ok)

theorem ubfmInput : ∀ {real : Type} [SailReal real] [SailReal.Laws real],
    ∃ x : Forms.MaskImmediate.Fields,
      Forms.Bitfield.wrongFields x = false ∧ (Forms.Bitfield.masks x).isSome = true ∧
      ∃ (_ : Int) (s : State), UserReady Forms.Bitfield.Ubfm.form s ∧
        ∀ t : State, t.regs = Register.SEE.set Forms.Bitfield.Ubfm.form.seeIndex s.regs →
          btiFault t = false := by
  intros
  exact ⟨⟨1, 1, 0, 31, 1, 0⟩, rfl, by decide +kernel, 0, start,
    (aluBase_stepInv 0).ready (by decide) rfl mappedAlu.1 mappedAlu.2,
    btiFault_of_btype mappedAlu.1.2.2.1⟩

end IsaWitness.Release.Export.InstructionFacts.TwoRun.DecodeNoErrAlu
