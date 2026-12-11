/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.MoveWide.Movz
public import IsaWitness.Std.Forms.MoveWide.Movk
public import IsaWitness.Std.Forms.LogicalShift.Eor
public import IsaWitness.Std.Forms.AddSubShift.Add
public import IsaWitness.Std.Kit.BtiDecodeCaseAtEl0
import all IsaWitness.Std.Forms.MoveWide.Movz
import all IsaWitness.Std.Forms.MoveWide.Movk
import all IsaWitness.Std.Forms.LogicalShift.Eor
import all IsaWitness.Std.Forms.AddSubShift.Add
import all IsaWitness.Std.Model.BtiStep

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Decode IsaWitness.Std.BtiStep
set_option autoImplicit false

namespace IsaWitness.Std.BtiStep

private theorem selectCaseAtEl0
    {F : Type} {f : Form} {enc : F → BitVec 32} {body : F → SailM Unit}
    {E : ExecSpec F} {ks : List Nat}
    (decoded : DecodeEq enc body f.seeIndex ks) (executed : ExecEq body E)
    (real : Type) [SailReal real] (fields : F) (pc : Int) (state : State)
    (el0 : state.regs.PSTATE.EL = 0#2) (a64 : state.regs.PSTATE.nRW = 0#1)
    (aa64 : featureAt state.regs .FEAT_AA64EL0 = true)
    (see : Register.SEE.get state.regs < f.seeIndex) :
    ∃ selected ∈ cases E f.seeIndex ks, selected.ctx.Holds state.regs ∧
      __DecodeA64 (real := real) pc (enc fields) state = (selected.prog real fields).run state := by
  have accepts : ∃ selected ∈ cases E f.seeIndex ks, selected.ctx.Holds state.regs := by
    cases enabled : featureAt state.regs .FEAT_BTI
    · refine ⟨caseOff E f.seeIndex ks, by simp [cases], ?_⟩
      intro atom member
      simp only [caseOff, List.mem_singleton] at member
      subst atom
      simp [Atom.holds, enabled]
    · refine ⟨caseOn E f.seeIndex ks, by simp [cases], ?_⟩
      intro atom member
      simp only [caseOn, List.mem_singleton] at member
      subst atom
      simp [Atom.holds, enabled]
  obtain ⟨selected, member, holds⟩ := accepts
  exact ⟨selected, member, holds, decodeCaseAtEl0 decoded executed selected member
    real fields pc state el0 a64 aa64 see holds⟩

end IsaWitness.Std.BtiStep

namespace IsaWitness.Std.Forms.MoveWide.Movz

open IsaWitness.Std.Forms.MoveWide

theorem decodeAtEl0 (real : Type) [SailReal real] (fields : Fields) (pc : Int) (state : State)
    (el0 : state.regs.PSTATE.EL = 0#2) (a64 : state.regs.PSTATE.nRW = 0#1)
    (aa64 : featureAt state.regs .FEAT_AA64EL0 = true)
    (see : Register.SEE.get state.regs < form.seeIndex) :
    ∃ selected ∈ spec.cases, selected.ctx.Holds state.regs ∧
      __DecodeA64 (real := real) pc (encode fields) state = (selected.prog real fields).run state :=
  BtiStep.selectCaseAtEl0 decode_eq (exec_eq .MoveWideOp_Z) real fields pc state el0 a64 aa64 see

end IsaWitness.Std.Forms.MoveWide.Movz

namespace IsaWitness.Std.Forms.MoveWide.Movk

open IsaWitness.Std.Forms.MoveWide

theorem decodeAtEl0 (real : Type) [SailReal real] (fields : Fields) (pc : Int) (state : State)
    (el0 : state.regs.PSTATE.EL = 0#2) (a64 : state.regs.PSTATE.nRW = 0#1)
    (aa64 : featureAt state.regs .FEAT_AA64EL0 = true)
    (see : Register.SEE.get state.regs < form.seeIndex) :
    ∃ selected ∈ spec.cases, selected.ctx.Holds state.regs ∧
      __DecodeA64 (real := real) pc (encode fields) state = (selected.prog real fields).run state :=
  BtiStep.selectCaseAtEl0 decode_eq (exec_eq .MoveWideOp_K) real fields pc state el0 a64 aa64 see

end IsaWitness.Std.Forms.MoveWide.Movk

namespace IsaWitness.Std.Forms.LogicalShift.Eor

open IsaWitness.Std.Forms.LogicalShift

theorem decodeAtEl0 (real : Type) [SailReal real] (fields : Fields) (pc : Int) (state : State)
    (el0 : state.regs.PSTATE.EL = 0#2) (a64 : state.regs.PSTATE.nRW = 0#1)
    (aa64 : featureAt state.regs .FEAT_AA64EL0 = true)
    (see : Register.SEE.get state.regs < form.seeIndex) :
    ∃ selected ∈ spec.cases, selected.ctx.Holds state.regs ∧
      __DecodeA64 (real := real) pc (encode fields) state = (selected.prog real fields).run state :=
  BtiStep.selectCaseAtEl0 decode_eq (exec_eq .LogicalOp_EOR false false operands) real fields pc state el0 a64 aa64 see

end IsaWitness.Std.Forms.LogicalShift.Eor

namespace IsaWitness.Std.Forms.AddSubShift.Add

open IsaWitness.Std.Forms.AddSubShift

theorem decodeAtEl0 (real : Type) [SailReal real] (fields : Fields) (pc : Int) (state : State)
    (el0 : state.regs.PSTATE.EL = 0#2) (a64 : state.regs.PSTATE.nRW = 0#1)
    (aa64 : featureAt state.regs .FEAT_AA64EL0 = true)
    (see : Register.SEE.get state.regs < form.seeIndex) :
    ∃ selected ∈ spec.cases, selected.ctx.Holds state.regs ∧
      __DecodeA64 (real := real) pc (encode fields) state = (selected.prog real fields).run state :=
  BtiStep.selectCaseAtEl0 decode_eq (execSpec_eq false false) real fields pc state el0 a64 aa64 see

end IsaWitness.Std.Forms.AddSubShift.Add
end
