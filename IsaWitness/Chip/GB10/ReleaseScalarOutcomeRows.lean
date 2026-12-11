/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.ReleaseOutcomeSelection
public import IsaWitness.Chip.GB10.ReleaseFlagArithmetic
import all IsaWitness.Chip.GB10.ReleaseFlagArithmetic
public import IsaWitness.Chip.GB10.ReleaseAddSubShiftDecode
import all IsaWitness.Chip.GB10.ReleaseAddSubShiftDecode
public import IsaWitness.Chip.GB10.ReleaseStackArithmetic
import all IsaWitness.Chip.GB10.ReleaseStackArithmetic
public import IsaWitness.Chip.GB10.ReleaseMaskArithmetic
import all IsaWitness.Chip.GB10.ReleaseMaskArithmetic
public import IsaWitness.Chip.GB10.ReleaseLogicalShift
import all IsaWitness.Chip.GB10.ReleaseLogicalShift
public import IsaWitness.Chip.GB10.ReleaseDirectBranch
import all IsaWitness.Chip.GB10.ReleaseDirectBranch
public import IsaWitness.Chip.GB10.ReleaseIndirectBranch
import all IsaWitness.Chip.GB10.ReleaseIndirectBranch
public import IsaWitness.Chip.GB10.ReleaseMoveWideDecode
import all IsaWitness.Chip.GB10.ReleaseMoveWideDecode
public import IsaWitness.Chip.GB10.ReleaseDivide
import all IsaWitness.Chip.GB10.ReleaseDivide
public import IsaWitness.Chip.GB10.ReleaseUdf
import all IsaWitness.Chip.GB10.ReleaseUdf
public import IsaWitness.Chip.GB10.ReleaseSvc
import all IsaWitness.Chip.GB10.ReleaseSvc

public section
namespace IsaWitness.Chip.GB10
set_option autoImplicit false

section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Chip

private noncomputable def adcsRow : ReleaseOutcomeForm where
  form := Forms.AddSubCarry.Adcs.form
  fields := Forms.AddSubCarry.Adcs.Fields
  encode := Forms.AddSubCarry.Adcs.encode
  side := fun _ _ Extra x s =>
    let after := BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.AddSubCarry.Adcs.form.seeIndex s.regs};
      Extra after ∧ (∀ t, Forms.AddSubCarry.body true false (Forms.AddSubCarry.Adcs.operands x) after = .ok () t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    exact gb10_adcs_selected (real := real) (Extra := Extra) x s phase ready latch chip word side


private noncomputable def sbcsRow : ReleaseOutcomeForm where
  form := Forms.AddSubCarry.Sbcs.form
  fields := Forms.AddSubCarry.Sbcs.Fields
  encode := Forms.AddSubCarry.Sbcs.encode
  side := fun _ _ Extra x s =>
    let after := BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.AddSubCarry.Sbcs.form.seeIndex s.regs};
      Extra after ∧ (∀ t, Forms.AddSubCarry.body true true (Forms.AddSubCarry.Sbcs.operands x) after = .ok () t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    exact gb10_sbcs_selected (real := real) (Extra := Extra) x s phase ready latch chip word side


private noncomputable def addsShiftRow : ReleaseOutcomeForm where
  form := Forms.AddSubShift.Adds.form
  fields := Forms.AddSubShift.Fields
  encode := Forms.AddSubShift.Adds.encode
  side := fun _ _ Extra x s =>
    let after := BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.AddSubShift.Adds.form.seeIndex s.regs};
      Extra after ∧ (∀ t, Forms.AddSubShift.execBody true false x after = .ok () t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    exact gb10_addsShift_selected (real := real) (Extra := Extra) x s phase ready latch chip word side


private noncomputable def subsShiftRow : ReleaseOutcomeForm where
  form := Forms.AddSubShift.Subs.form
  fields := Forms.AddSubShift.Fields
  encode := Forms.AddSubShift.Subs.encode
  side := fun _ _ Extra x s =>
    let after := BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.AddSubShift.Subs.form.seeIndex s.regs};
      Extra after ∧ (∀ t, Forms.AddSubShift.execBody true true x after = .ok () t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    exact gb10_subsShift_selected (real := real) (Extra := Extra) x s phase ready latch chip word side


private noncomputable def addsImmRow : ReleaseOutcomeForm where
  form := Forms.AddSubImm.Adds.form
  fields := Forms.AddSubImm.Fields
  encode := Forms.AddSubImm.Adds.encode
  side := fun _ _ Extra x s =>
    let after := BtiStep.bumpsState [3925] {s with regs := Register.SEE.set Forms.AddSubImm.Adds.form.seeIndex s.regs};
      Extra after ∧ (∀ t, Forms.AddSubImm.execBody true false x after = .ok () t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    exact gb10_addsImm_selected (real := real) (Extra := Extra) x s phase ready latch chip word side


private noncomputable def subsImmRow : ReleaseOutcomeForm where
  form := Forms.AddSubImm.Subs.form
  fields := Forms.AddSubImm.Fields
  encode := Forms.AddSubImm.Subs.encode
  side := fun _ _ Extra x s =>
    let after := BtiStep.bumpsState [3927] {s with regs := Register.SEE.set Forms.AddSubImm.Subs.form.seeIndex s.regs};
      Extra after ∧ (∀ t, Forms.AddSubImm.execBody true true x after = .ok () t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    exact gb10_subsImm_selected (real := real) (Extra := Extra) x s phase ready latch chip word side


private noncomputable def subsExtendRow : ReleaseOutcomeForm where
  form := Forms.AddSubExtend.Subs.form
  fields := Forms.AddSubExtend.Subs.Fields
  encode := Forms.AddSubExtend.Subs.encode
  side := fun _ _ Extra x s =>
    let after := BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.AddSubExtend.Subs.form.seeIndex s.regs};
      Extra after ∧ (∀ t, Forms.AddSubExtend.body true true (Forms.AddSubExtend.Subs.operands x) after = .ok () t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    exact gb10_subsExtend_selected (real := real) (Extra := Extra) x s phase ready latch chip word side


private noncomputable def andsImmRow : ReleaseOutcomeForm where
  form := Forms.LogicalImm.Ands.form
  fields := Forms.MaskImmediate.Fields
  encode := Forms.LogicalImm.Ands.encode
  side := fun _ _ Extra x s =>
    let after := BtiStep.bumpsState [3947, 3948, 3949] {s with regs := Register.SEE.set Forms.LogicalImm.Ands.form.seeIndex s.regs};
      Extra after ∧ (∀ t, Forms.LogicalImm.execBody .LogicalOp_AND true x after = .ok () t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    exact gb10_andsImm_selected (real := real) (Extra := Extra) x s phase ready latch chip word side


private noncomputable def andsShiftRow : ReleaseOutcomeForm where
  form := Forms.LogicalShift.Ands.form
  fields := Forms.LogicalShift.Ands.Fields
  encode := Forms.LogicalShift.Ands.encode
  side := fun _ _ Extra x s =>
    let after := BtiStep.bumpsState [3960, 3961] {s with regs := Register.SEE.set Forms.LogicalShift.Ands.form.seeIndex s.regs};
      Extra after ∧ (∀ t, Forms.LogicalShift.body .LogicalOp_AND false true (Forms.LogicalShift.Ands.operands x) after = .ok () t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    exact gb10_andsShift_selected (real := real) (Extra := Extra) x s phase ready latch chip word side


private noncomputable def bicsShiftRow : ReleaseOutcomeForm where
  form := Forms.LogicalShift.Bics.form
  fields := Forms.LogicalShift.Bics.Fields
  encode := Forms.LogicalShift.Bics.encode
  side := fun _ _ Extra x s =>
    let after := BtiStep.bumpsState [3964, 3965] {s with regs := Register.SEE.set Forms.LogicalShift.Bics.form.seeIndex s.regs};
      Extra after ∧ (∀ t, Forms.LogicalShift.body .LogicalOp_AND true true (Forms.LogicalShift.Bics.operands x) after = .ok () t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    exact gb10_bicsShift_selected (real := real) (Extra := Extra) x s phase ready latch chip word side


private noncomputable def ccmpRegRow : ReleaseOutcomeForm where
  form := Forms.Conditional.CcmpReg.form
  fields := Forms.Conditional.CcmpReg.Fields
  encode := Forms.Conditional.CcmpReg.encode
  side := fun _ _ Extra x s =>
    let after := BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.Conditional.CcmpReg.form.seeIndex s.regs};
      Extra after ∧ (∀ t, Forms.Conditional.body (.compareReg true) (Forms.Conditional.CcmpReg.operands x) after = .ok () t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    exact gb10_ccmpReg_selected (real := real) (Extra := Extra) x s phase ready latch chip word side


private noncomputable def ccmnImmRow : ReleaseOutcomeForm where
  form := Forms.Conditional.CcmnImm.form
  fields := Forms.Conditional.CcmnImm.Fields
  encode := Forms.Conditional.CcmnImm.encode
  side := fun _ _ Extra x s =>
    let after := BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.Conditional.CcmnImm.form.seeIndex s.regs};
      Extra after ∧ (∀ t, Forms.Conditional.body (.compareImm false) (Forms.Conditional.CcmnImm.operands x) after = .ok () t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    exact gb10_ccmnImm_selected (real := real) (Extra := Extra) x s phase ready latch chip word side


private noncomputable def ccmpImmRow : ReleaseOutcomeForm where
  form := Forms.Conditional.CcmpImm.form
  fields := Forms.Conditional.CcmpImm.Fields
  encode := Forms.Conditional.CcmpImm.encode
  side := fun _ _ Extra x s =>
    let after := BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.Conditional.CcmpImm.form.seeIndex s.regs};
      Extra after ∧ (∀ t, Forms.Conditional.body (.compareImm true) (Forms.Conditional.CcmpImm.operands x) after = .ok () t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    exact gb10_ccmpImm_selected (real := real) (Extra := Extra) x s phase ready latch chip word side

end

section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Chip
open Forms.AddSubShift

private noncomputable def addSubShiftAddRow : ReleaseOutcomeForm where
  form := (addSubShiftForm false)
  fields := Fields
  encode := addSubShiftEncode false
  side := fun _ _ Extra x s =>
    let after := {s with regs := Register.SEE.set (addSubShiftForm false).seeIndex s.regs};
      Extra after ∧ (∀ t, execBody false false x after = .ok () t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    exact gb10_addSubShift_selected (real := real) (Extra := Extra) false x s phase ready latch chip word side


private noncomputable def addSubShiftSubRow : ReleaseOutcomeForm where
  form := (addSubShiftForm true)
  fields := Fields
  encode := addSubShiftEncode true
  side := fun _ _ Extra x s =>
    let after := {s with regs := Register.SEE.set (addSubShiftForm true).seeIndex s.regs};
      Extra after ∧ (∀ t, execBody false true x after = .ok () t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    exact gb10_addSubShift_selected (real := real) (Extra := Extra) true x s phase ready latch chip word side

end

section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Forms.AddSubShift (writeX64)
open IsaWitness.Chip

private noncomputable def addImmRow : ReleaseOutcomeForm where
  form := Forms.AddSubImm.Add.form
  fields := Forms.AddSubImm.Fields
  encode := Forms.AddSubImm.Add.encode
  side := fun _ _ Extra x s =>
    let after := BtiStep.bumpsState [3924] {s with regs := Register.SEE.set Forms.AddSubImm.Add.form.seeIndex s.regs};
      Extra after ∧ (∀ t, Forms.AddSubImm.execBody false false x after = .ok () t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    exact gb10_addImm_selected (real := real) (Extra := Extra) x s phase ready latch chip word side


private noncomputable def subImmRow : ReleaseOutcomeForm where
  form := Forms.AddSubImm.Sub.form
  fields := Forms.AddSubImm.Fields
  encode := Forms.AddSubImm.Sub.encode
  side := fun _ _ Extra x s =>
    let after := BtiStep.bumpsState [3926] {s with regs := Register.SEE.set Forms.AddSubImm.Sub.form.seeIndex s.regs};
      Extra after ∧ (∀ t, Forms.AddSubImm.execBody false true x after = .ok () t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    exact gb10_subImm_selected (real := real) (Extra := Extra) x s phase ready latch chip word side


private noncomputable def addExtendRow : ReleaseOutcomeForm where
  form := Forms.AddSubExtend.Add.form
  fields := Forms.AddSubExtend.Add.Fields
  encode := Forms.AddSubExtend.Add.encode
  side := fun _ _ Extra x s =>
    let after := BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.AddSubExtend.Add.form.seeIndex s.regs};
      Extra after ∧ (∀ t, Forms.AddSubExtend.body false false (Forms.AddSubExtend.Add.operands x) after = .ok () t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    exact gb10_addExtend_selected (real := real) (Extra := Extra) x s phase ready latch chip word side


private noncomputable def subExtendRow : ReleaseOutcomeForm where
  form := Forms.AddSubExtend.Sub.form
  fields := Forms.AddSubExtend.Sub.Fields
  encode := Forms.AddSubExtend.Sub.encode
  side := fun _ _ Extra x s =>
    let after := BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.AddSubExtend.Sub.form.seeIndex s.regs};
      Extra after ∧ (∀ t, Forms.AddSubExtend.body false true (Forms.AddSubExtend.Sub.operands x) after = .ok () t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    exact gb10_subExtend_selected (real := real) (Extra := Extra) x s phase ready latch chip word side

end

section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Forms.MaskImmediate (Fields)
open IsaWitness.Chip

private noncomputable def andImmRow : ReleaseOutcomeForm where
  form := Forms.LogicalImm.And.form
  fields := Fields
  encode := Forms.LogicalImm.And.encode
  side := fun _ _ Extra x s =>
    let after := BtiStep.bumpsState [3944, 3945, 3946] {s with regs := Register.SEE.set Forms.LogicalImm.And.form.seeIndex s.regs};
      Extra after ∧
        (∀ t, Forms.LogicalImm.execBody .LogicalOp_AND false x after = .ok () t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    exact gb10_andImm_selected (real := real) (Extra := Extra) x s phase ready latch chip word side


private noncomputable def eorImmRow : ReleaseOutcomeForm where
  form := Forms.LogicalImm.Eor.form
  fields := Fields
  encode := Forms.LogicalImm.Eor.encode
  side := fun _ _ Extra x s =>
    let after := BtiStep.bumpsState [3950, 3951, 3952] {s with regs := Register.SEE.set Forms.LogicalImm.Eor.form.seeIndex s.regs};
      Extra after ∧
        (∀ t, Forms.LogicalImm.execBody .LogicalOp_EOR false x after = .ok () t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    exact gb10_eorImm_selected (real := real) (Extra := Extra) x s phase ready latch chip word side


private noncomputable def orrImmRow : ReleaseOutcomeForm where
  form := Forms.LogicalImm.Orr.form
  fields := Fields
  encode := Forms.LogicalImm.Orr.encode
  side := fun _ _ Extra x s =>
    let after := BtiStep.bumpsState [3953, 3954, 3955] {s with regs := Register.SEE.set Forms.LogicalImm.Orr.form.seeIndex s.regs};
      Extra after ∧
        (∀ t, Forms.LogicalImm.execBody .LogicalOp_ORR false x after = .ok () t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    exact gb10_orrImm_selected (real := real) (Extra := Extra) x s phase ready latch chip word side


private noncomputable def bfmRow : ReleaseOutcomeForm where
  form := Forms.Bitfield.Bfm.form
  fields := Fields
  encode := Forms.Bitfield.Bfm.encode
  side := fun _ _ Extra x s =>
    let after := BtiStep.bumpsState [3977, 3978, 3979, 3980] {s with regs := Register.SEE.set Forms.Bitfield.Bfm.form.seeIndex s.regs};
      Extra after ∧
        (∀ t, Forms.Bitfield.execBody false false x after = .ok () t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    exact gb10_bfm_selected (real := real) (Extra := Extra) x s phase ready latch chip word side


private noncomputable def sbfmRow : ReleaseOutcomeForm where
  form := Forms.Bitfield.Sbfm.form
  fields := Fields
  encode := Forms.Bitfield.Sbfm.encode
  side := fun _ _ Extra x s =>
    let after := BtiStep.bumpsState [3981, 3982, 3983, 3984] {s with regs := Register.SEE.set Forms.Bitfield.Sbfm.form.seeIndex s.regs};
      Extra after ∧
        (∀ t, Forms.Bitfield.execBody true true x after = .ok () t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    exact gb10_sbfm_selected (real := real) (Extra := Extra) x s phase ready latch chip word side


private noncomputable def ubfmRow : ReleaseOutcomeForm where
  form := Forms.Bitfield.Ubfm.form
  fields := Fields
  encode := Forms.Bitfield.Ubfm.encode
  side := fun _ _ Extra x s =>
    let after := BtiStep.bumpsState [3985, 3986, 3987, 3988] {s with regs := Register.SEE.set Forms.Bitfield.Ubfm.form.seeIndex s.regs};
      Extra after ∧
        (∀ t, Forms.Bitfield.execBody false true x after = .ok () t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    exact gb10_ubfm_selected (real := real) (Extra := Extra) x s phase ready latch chip word side

end

section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Chip
open IsaWitness.Std.Forms.LogicalShift

private noncomputable def andShiftRow : ReleaseOutcomeForm where
  form := And.form
  fields := And.Fields
  encode := And.encode
  side := fun _ _ Extra x s =>
    let after := BtiStep.bumpsState [3958, 3959] {s with regs := Register.SEE.set And.form.seeIndex s.regs};
      Extra after ∧ (∀ t, body .LogicalOp_AND false false (And.operands x) after = .ok () t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    exact gb10_andShift_selected (real := real) (Extra := Extra) x s phase ready latch chip word side


private noncomputable def bicShiftRow : ReleaseOutcomeForm where
  form := Bic.form
  fields := Bic.Fields
  encode := Bic.encode
  side := fun _ _ Extra x s =>
    let after := BtiStep.bumpsState [3962, 3963] {s with regs := Register.SEE.set Bic.form.seeIndex s.regs};
      Extra after ∧ (∀ t, body .LogicalOp_AND true false (Bic.operands x) after = .ok () t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    exact gb10_bicShift_selected (real := real) (Extra := Extra) x s phase ready latch chip word side


private noncomputable def eonShiftRow : ReleaseOutcomeForm where
  form := Eon.form
  fields := Eon.Fields
  encode := Eon.encode
  side := fun _ _ Extra x s =>
    let after := BtiStep.bumpsState [3966, 3967] {s with regs := Register.SEE.set Eon.form.seeIndex s.regs};
      Extra after ∧ (∀ t, body .LogicalOp_EOR true false (Eon.operands x) after = .ok () t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    exact gb10_eonShift_selected (real := real) (Extra := Extra) x s phase ready latch chip word side


private noncomputable def eorShiftRow : ReleaseOutcomeForm where
  form := Eor.form
  fields := Eor.Fields
  encode := Eor.encode
  side := fun _ _ Extra x s =>
    let after := BtiStep.bumpsState [3968, 3969] {s with regs := Register.SEE.set Eor.form.seeIndex s.regs};
      Extra after ∧ (∀ t, body .LogicalOp_EOR false false (Eor.operands x) after = .ok () t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    exact gb10_eorShift_selected (real := real) (Extra := Extra) x s phase ready latch chip word side


private noncomputable def ornShiftRow : ReleaseOutcomeForm where
  form := Orn.form
  fields := Orn.Fields
  encode := Orn.encode
  side := fun _ _ Extra x s =>
    let after := BtiStep.bumpsState [3970, 3971] {s with regs := Register.SEE.set Orn.form.seeIndex s.regs};
      Extra after ∧ (∀ t, body .LogicalOp_ORR true false (Orn.operands x) after = .ok () t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    exact gb10_ornShift_selected (real := real) (Extra := Extra) x s phase ready latch chip word side


private noncomputable def orrShiftRow : ReleaseOutcomeForm where
  form := Orr.form
  fields := Orr.Fields
  encode := Orr.encode
  side := fun _ _ Extra x s =>
    let after := BtiStep.bumpsState [3972, 3973] {s with regs := Register.SEE.set Orr.form.seeIndex s.regs};
      Extra after ∧ (∀ t, body .LogicalOp_ORR false false (Orr.operands x) after = .ok () t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    exact gb10_orrShift_selected (real := real) (Extra := Extra) x s phase ready latch chip word side

end

section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Forms.Branch
open IsaWitness.Std.SimdAccess
open IsaWitness.Chip

private noncomputable def bRow : ReleaseOutcomeForm where
  form := B.form
  fields := BitVec 26
  encode := B.encode
  side := fun _ _ Extra x s =>
    ∀ t, B.body x {s with regs := Register.SEE.set B.form.seeIndex s.regs} = .ok () t → Extra t
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    exact gb10_b_selected (real := real) (Extra := Extra) x s phase ready latch chip word side


private noncomputable def blRow : ReleaseOutcomeForm where
  form := BL.form
  fields := BitVec 26
  encode := BL.encode
  side := fun _ _ Extra x s =>
    let after := BtiStep.bumpsState [] {s with regs := Register.SEE.set BL.form.seeIndex s.regs};
      ∀ t, BL.body x after = .ok () t → Extra t
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    exact gb10_bl_selected (real := real) (Extra := Extra) x s phase ready latch chip word side


private noncomputable def bcondRow : ReleaseOutcomeForm where
  form := BCond.form
  fields := BCond.Fields
  encode := BCond.encode
  side := fun _ _ Extra x s =>
    ∀ t, BCond.body x {s with regs := Register.SEE.set BCond.form.seeIndex s.regs} = .ok () t → Extra t
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    exact gb10_bcond_selected (real := real) (Extra := Extra) x s phase ready latch chip word side


private noncomputable def cbnzRow : ReleaseOutcomeForm where
  form := CBNZ.form
  fields := CBNZ.Fields
  encode := CBNZ.encode
  side := fun _ _ Extra x s =>
    ∀ t, CBNZ.body x {s with regs := Register.SEE.set CBNZ.form.seeIndex s.regs} = .ok () t → Extra t
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    exact gb10_cbnz_selected (real := real) (Extra := Extra) x s phase ready latch chip word side


private noncomputable def cbzRow : ReleaseOutcomeForm where
  form := CBZ.form
  fields := CBZ.Fields
  encode := CBZ.encode
  side := fun _ _ Extra x s =>
    ∀ t, CBZ.body x {s with regs := Register.SEE.set CBZ.form.seeIndex s.regs} = .ok () t → Extra t
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    exact gb10_cbz_selected (real := real) (Extra := Extra) x s phase ready latch chip word side


private noncomputable def tbnzRow : ReleaseOutcomeForm where
  form := TBNZ.form
  fields := TBNZ.Fields
  encode := TBNZ.encode
  side := fun _ _ Extra x s =>
    ∀ t, TBNZ.body x {s with regs := Register.SEE.set TBNZ.form.seeIndex s.regs} = .ok () t → Extra t
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    exact gb10_tbnz_selected (real := real) (Extra := Extra) x s phase ready latch chip word side


private noncomputable def tbzRow : ReleaseOutcomeForm where
  form := TBZ.form
  fields := TBZ.Fields
  encode := TBZ.encode
  side := fun _ _ Extra x s =>
    ∀ t, TBZ.body x {s with regs := Register.SEE.set TBZ.form.seeIndex s.regs} = .ok () t → Extra t
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    exact gb10_tbz_selected (real := real) (Extra := Extra) x s phase ready latch chip word side

end

section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Forms.Branch
open IsaWitness.Std.SimdAccess
open IsaWitness.Chip

private noncomputable def blrRow : ReleaseOutcomeForm where
  form := BLR.form
  fields := BLR.Fields
  encode := BLR.encode
  side := fun _ _ Extra x s =>
    let after := BtiStep.bumpsState [4005] {s with regs := Register.SEE.set BLR.form.seeIndex s.regs};
      ∀ t, BLR.body x after = .ok () t → Extra t
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    exact gb10_blr_selected (real := real) (Extra := Extra) x s phase ready latch chip word side


private noncomputable def brRow : ReleaseOutcomeForm where
  form := BR.form
  fields := BR.Fields
  encode := BR.encode
  side := fun _ _ Extra x s =>
    let after := BtiStep.bumpsState [4007] {s with regs := Register.SEE.set BR.form.seeIndex s.regs};
      ∀ t, BR.body x after = .ok () t → Extra t
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    exact gb10_br_selected (real := real) (Extra := Extra) x s phase ready latch chip word side


private noncomputable def retRow : ReleaseOutcomeForm where
  form := RET.form
  fields := RET.Fields
  encode := RET.encode
  side := fun _ _ Extra x s =>
    let after := BtiStep.bumpsState [4009] {s with regs := Register.SEE.set RET.form.seeIndex s.regs};
      ∀ t, RET.body x after = .ok () t → Extra t
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    exact gb10_ret_selected (real := real) (Extra := Extra) x s phase ready latch chip word side

end

section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Forms.AddSubShift (writeX64)
open IsaWitness.Chip
open Forms.MoveWide

private noncomputable def moveWideMovkRow : ReleaseOutcomeForm where
  form := (moveWideForm .MoveWideOp_K)
  fields := Fields
  encode := moveWideEncode .MoveWideOp_K
  side := fun _ _ Extra x s =>
    let after := BtiStep.bumpsState (moveWideSites .MoveWideOp_K)
        {s with regs := Register.SEE.set (moveWideForm .MoveWideOp_K).seeIndex s.regs};
      Extra after ∧ (∀ t, execBody .MoveWideOp_K x after = .ok () t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    exact gb10_moveWide_selected (real := real) (Extra := Extra) .MoveWideOp_K x s phase ready latch chip word side


private noncomputable def moveWideMovnRow : ReleaseOutcomeForm where
  form := (moveWideForm .MoveWideOp_N)
  fields := Fields
  encode := moveWideEncode .MoveWideOp_N
  side := fun _ _ Extra x s =>
    let after := BtiStep.bumpsState (moveWideSites .MoveWideOp_N)
        {s with regs := Register.SEE.set (moveWideForm .MoveWideOp_N).seeIndex s.regs};
      Extra after ∧ (∀ t, execBody .MoveWideOp_N x after = .ok () t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    exact gb10_moveWide_selected (real := real) (Extra := Extra) .MoveWideOp_N x s phase ready latch chip word side


private noncomputable def moveWideMovzRow : ReleaseOutcomeForm where
  form := (moveWideForm .MoveWideOp_Z)
  fields := Fields
  encode := moveWideEncode .MoveWideOp_Z
  side := fun _ _ Extra x s =>
    let after := BtiStep.bumpsState (moveWideSites .MoveWideOp_Z)
        {s with regs := Register.SEE.set (moveWideForm .MoveWideOp_Z).seeIndex s.regs};
      Extra after ∧ (∀ t, execBody .MoveWideOp_Z x after = .ok () t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    exact gb10_moveWide_selected (real := real) (Extra := Extra) .MoveWideOp_Z x s phase ready latch chip word side

end

section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Chip

private noncomputable def sdivRow : ReleaseOutcomeForm where
  form := Forms.Divide.Sdiv.form
  fields := Forms.Divide.Sdiv.Fields
  encode := Forms.Divide.Sdiv.encode
  side := fun real _ Extra x s =>
    let after := {s with regs := Register.SEE.set Forms.Divide.Sdiv.form.seeIndex s.regs};
      ∀ t, Forms.Divide.body real false (Forms.Divide.Sdiv.operands x) after = .ok () t → Extra t
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    exact gb10_sdiv_selected (real := real) (Extra := Extra) x s phase ready latch chip word side


private noncomputable def udivRow : ReleaseOutcomeForm where
  form := Forms.Divide.Udiv.form
  fields := Forms.Divide.Udiv.Fields
  encode := Forms.Divide.Udiv.encode
  side := fun real _ Extra x s =>
    let after := {s with regs := Register.SEE.set Forms.Divide.Udiv.form.seeIndex s.regs};
      ∀ t, Forms.Divide.body real true (Forms.Divide.Udiv.operands x) after = .ok () t → Extra t
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    exact gb10_udiv_selected (real := real) (Extra := Extra) x s phase ready latch chip word side

end

section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Forms.System.Udf
open IsaWitness.Chip

private noncomputable def udfRow : ReleaseOutcomeForm where
  form := form
  fields := Fields
  encode := encode
  side := fun _ _ Extra _ s =>
    Extra {s with regs := Register.SEE.set form.seeIndex s.regs}
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    exact gb10_udf_selected (real := real) (Extra := Extra) x s phase ready latch chip word side

end

section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Regime
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Forms.System.Svc
open IsaWitness.Chip

private noncomputable def svcRow : ReleaseOutcomeForm where
  form := form
  fields := Fields
  encode := encode
  side := fun _ _ _ _ _ =>
    True
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    exact gb10_svc_selected (real := real) (Extra := Extra) x s phase ready latch chip word

end

noncomputable def releaseScalarOutcomeRows : List ReleaseOutcomeForm := [
  adcsRow, sbcsRow, addsShiftRow, subsShiftRow, addsImmRow, subsImmRow, subsExtendRow, andsImmRow, andsShiftRow, bicsShiftRow, ccmpRegRow, ccmnImmRow, ccmpImmRow, addSubShiftAddRow, addSubShiftSubRow, addImmRow, subImmRow, addExtendRow, subExtendRow, andImmRow, eorImmRow, orrImmRow, bfmRow, sbfmRow, ubfmRow, andShiftRow, bicShiftRow, eonShiftRow, eorShiftRow, ornShiftRow, orrShiftRow, bRow, blRow, bcondRow, cbnzRow, cbzRow, tbnzRow, tbzRow, blrRow, brRow, retRow, moveWideMovkRow, moveWideMovnRow, moveWideMovzRow, sdivRow, udivRow, udfRow, svcRow
]

end IsaWitness.Chip.GB10
end
