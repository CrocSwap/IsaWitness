/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.CheckedForms
import all IsaWitness.Std.Cycle.Proof.S7Inventory
import all IsaWitness.Std.Forms.Table

open Sail ArmFull IsaWitness.Std
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

macro "order_cases_next" : tactic =>
  `(tactic| (intro c hc _ _ _; cases_head hc; repeat' (rcases hc with _ | ⟨_, hc⟩); all_goals repeat' (first | exact Or.inr ⟨Prog.Calls.done, Prog.Raises.done⟩ | order_step)))

@[expose] def indexOfInteger {f : Form} (_ : FormWitness f) : Form := f

private theorem okInteger0 : SimpleErrorForm Forms.Cssc.Abs.witness :=
  ⟨by decide +kernel, by order_cases_next⟩

private theorem okInteger1 : SimpleErrorForm Forms.FlagManipulate.Axflag.witness :=
  ⟨by decide +kernel, by order_cases_next⟩

private theorem okInteger2 : SimpleErrorForm Forms.Conditional.CcmnReg.witness :=
  ⟨by decide +kernel, by order_cases_next⟩

private theorem okInteger3 : SimpleErrorForm Forms.Conditional.CcmpReg.witness :=
  ⟨by decide +kernel, by order_cases_next⟩

private theorem okInteger4 : SimpleErrorForm Forms.Conditional.CcmnImm.witness :=
  ⟨by decide +kernel, by order_cases_next⟩

private theorem okInteger5 : SimpleErrorForm Forms.Conditional.CcmpImm.witness :=
  ⟨by decide +kernel, by order_cases_next⟩

private theorem okInteger6 : SimpleErrorForm Forms.FlagManipulate.Cfinv.witness :=
  ⟨by decide +kernel, by order_cases_next⟩

private theorem okInteger7 : SimpleErrorForm Forms.Cssc.Cnt.witness :=
  ⟨by decide +kernel, by order_cases_next⟩

private theorem okInteger8 : SimpleErrorForm Forms.Crc.Crc32.witness :=
  ⟨by decide +kernel, by order_cases_next⟩

private theorem okInteger9 : SimpleErrorForm Forms.Crc.Crc32c.witness :=
  ⟨by decide +kernel, by order_cases_next⟩

private theorem okInteger10 : SimpleErrorForm Forms.Conditional.Csel.witness :=
  ⟨by decide +kernel, by order_cases_next⟩

private theorem okInteger11 : SimpleErrorForm Forms.Conditional.Csinc.witness :=
  ⟨by decide +kernel, by order_cases_next⟩

private theorem okInteger12 : SimpleErrorForm Forms.Conditional.Csinv.witness :=
  ⟨by decide +kernel, by order_cases_next⟩

private theorem okInteger13 : SimpleErrorForm Forms.Conditional.Csneg.witness :=
  ⟨by decide +kernel, by order_cases_next⟩

private theorem okInteger14 : SimpleErrorForm Forms.Cssc.Ctz.witness :=
  ⟨by decide +kernel, by order_cases_next⟩

private theorem okInteger15 : SimpleErrorForm Forms.Multiply.Madd.witness :=
  ⟨by decide +kernel, by order_cases_next⟩

private theorem okInteger16 : SimpleErrorForm Forms.Multiply.Msub.witness :=
  ⟨by decide +kernel, by order_cases_next⟩

private theorem okInteger17 : SimpleErrorForm Forms.FlagManipulate.Rmif.witness :=
  ⟨by decide +kernel, by order_cases_next⟩

private theorem okInteger18 : SimpleErrorForm Forms.Divide.Sdiv.witness :=
  ⟨by decide +kernel, by order_cases_next⟩

private theorem okInteger19 : SimpleErrorForm Forms.Divide.Udiv.witness :=
  ⟨by decide +kernel, by order_cases_next⟩

private theorem okInteger20 : SimpleErrorForm Forms.FlagManipulate.Setf.witness :=
  ⟨by decide +kernel, by order_cases_next⟩

private theorem okInteger21 : SimpleErrorForm Forms.Multiply.Smaddl.witness :=
  ⟨by decide +kernel, by order_cases_next⟩

private theorem okInteger22 : SimpleErrorForm Forms.MultiplySubLong.Smsubl.witness :=
  ⟨by decide +kernel, by order_cases_next⟩

private theorem okInteger23 : SimpleErrorForm Forms.Multiply.Umaddl.witness :=
  ⟨by decide +kernel, by order_cases_next⟩

private theorem okInteger24 : SimpleErrorForm Forms.MultiplySubLong.Umsubl.witness :=
  ⟨by decide +kernel, by order_cases_next⟩

private theorem okInteger25 : SimpleErrorForm Forms.Cssc.Smax.witness :=
  ⟨by decide +kernel, by order_cases_next⟩

private theorem okInteger26 : SimpleErrorForm Forms.Cssc.Smin.witness :=
  ⟨by decide +kernel, by order_cases_next⟩

private theorem okInteger27 : SimpleErrorForm Forms.Multiply.Smulh.witness :=
  ⟨by decide +kernel, by order_cases_next⟩

private theorem okInteger28 : SimpleErrorForm Forms.Multiply.Umulh.witness :=
  ⟨by decide +kernel, by order_cases_next⟩

private theorem okInteger29 : SimpleErrorForm Forms.SubtractPointer.Subp.witness :=
  ⟨by decide +kernel, by order_cases_next⟩

private theorem okInteger30 : SimpleErrorForm Forms.SubtractPointer.Subps.witness :=
  ⟨by decide +kernel, by order_cases_next⟩

private theorem okInteger31 : SimpleErrorForm Forms.Cssc.Umax.witness :=
  ⟨by decide +kernel, by order_cases_next⟩

private theorem okInteger32 : SimpleErrorForm Forms.Cssc.Umin.witness :=
  ⟨by decide +kernel, by order_cases_next⟩

private theorem okInteger33 : SimpleErrorForm Forms.FlagManipulate.Xaflag.witness :=
  ⟨by decide +kernel, by order_cases_next⟩

@[expose] noncomputable def formsInteger : List Form :=
  [indexOfInteger Forms.Cssc.Abs.witness,
   indexOfInteger Forms.FlagManipulate.Axflag.witness,
   indexOfInteger Forms.Conditional.CcmnReg.witness,
   indexOfInteger Forms.Conditional.CcmpReg.witness,
   indexOfInteger Forms.Conditional.CcmnImm.witness,
   indexOfInteger Forms.Conditional.CcmpImm.witness,
   indexOfInteger Forms.FlagManipulate.Cfinv.witness,
   indexOfInteger Forms.Cssc.Cnt.witness,
   indexOfInteger Forms.Crc.Crc32.witness,
   indexOfInteger Forms.Crc.Crc32c.witness,
   indexOfInteger Forms.Conditional.Csel.witness,
   indexOfInteger Forms.Conditional.Csinc.witness,
   indexOfInteger Forms.Conditional.Csinv.witness,
   indexOfInteger Forms.Conditional.Csneg.witness,
   indexOfInteger Forms.Cssc.Ctz.witness,
   indexOfInteger Forms.Multiply.Madd.witness,
   indexOfInteger Forms.Multiply.Msub.witness,
   indexOfInteger Forms.FlagManipulate.Rmif.witness,
   indexOfInteger Forms.Divide.Sdiv.witness,
   indexOfInteger Forms.Divide.Udiv.witness,
   indexOfInteger Forms.FlagManipulate.Setf.witness,
   indexOfInteger Forms.Multiply.Smaddl.witness,
   indexOfInteger Forms.MultiplySubLong.Smsubl.witness,
   indexOfInteger Forms.Multiply.Umaddl.witness,
   indexOfInteger Forms.MultiplySubLong.Umsubl.witness,
   indexOfInteger Forms.Cssc.Smax.witness,
   indexOfInteger Forms.Cssc.Smin.witness,
   indexOfInteger Forms.Multiply.Smulh.witness,
   indexOfInteger Forms.Multiply.Umulh.witness,
   indexOfInteger Forms.SubtractPointer.Subp.witness,
   indexOfInteger Forms.SubtractPointer.Subps.witness,
   indexOfInteger Forms.Cssc.Umax.witness,
   indexOfInteger Forms.Cssc.Umin.witness,
   indexOfInteger Forms.FlagManipulate.Xaflag.witness]

theorem checkedInteger : CheckedForms formsInteger := by
  refine CheckedForms.cons Forms.Cssc.Abs.witness rfl okInteger0 ?_
  refine CheckedForms.cons Forms.FlagManipulate.Axflag.witness rfl okInteger1 ?_
  refine CheckedForms.cons Forms.Conditional.CcmnReg.witness rfl okInteger2 ?_
  refine CheckedForms.cons Forms.Conditional.CcmpReg.witness rfl okInteger3 ?_
  refine CheckedForms.cons Forms.Conditional.CcmnImm.witness rfl okInteger4 ?_
  refine CheckedForms.cons Forms.Conditional.CcmpImm.witness rfl okInteger5 ?_
  refine CheckedForms.cons Forms.FlagManipulate.Cfinv.witness rfl okInteger6 ?_
  refine CheckedForms.cons Forms.Cssc.Cnt.witness rfl okInteger7 ?_
  refine CheckedForms.cons Forms.Crc.Crc32.witness rfl okInteger8 ?_
  refine CheckedForms.cons Forms.Crc.Crc32c.witness rfl okInteger9 ?_
  refine CheckedForms.cons Forms.Conditional.Csel.witness rfl okInteger10 ?_
  refine CheckedForms.cons Forms.Conditional.Csinc.witness rfl okInteger11 ?_
  refine CheckedForms.cons Forms.Conditional.Csinv.witness rfl okInteger12 ?_
  refine CheckedForms.cons Forms.Conditional.Csneg.witness rfl okInteger13 ?_
  refine CheckedForms.cons Forms.Cssc.Ctz.witness rfl okInteger14 ?_
  refine CheckedForms.cons Forms.Multiply.Madd.witness rfl okInteger15 ?_
  refine CheckedForms.cons Forms.Multiply.Msub.witness rfl okInteger16 ?_
  refine CheckedForms.cons Forms.FlagManipulate.Rmif.witness rfl okInteger17 ?_
  refine CheckedForms.cons Forms.Divide.Sdiv.witness rfl okInteger18 ?_
  refine CheckedForms.cons Forms.Divide.Udiv.witness rfl okInteger19 ?_
  refine CheckedForms.cons Forms.FlagManipulate.Setf.witness rfl okInteger20 ?_
  refine CheckedForms.cons Forms.Multiply.Smaddl.witness rfl okInteger21 ?_
  refine CheckedForms.cons Forms.MultiplySubLong.Smsubl.witness rfl okInteger22 ?_
  refine CheckedForms.cons Forms.Multiply.Umaddl.witness rfl okInteger23 ?_
  refine CheckedForms.cons Forms.MultiplySubLong.Umsubl.witness rfl okInteger24 ?_
  refine CheckedForms.cons Forms.Cssc.Smax.witness rfl okInteger25 ?_
  refine CheckedForms.cons Forms.Cssc.Smin.witness rfl okInteger26 ?_
  refine CheckedForms.cons Forms.Multiply.Smulh.witness rfl okInteger27 ?_
  refine CheckedForms.cons Forms.Multiply.Umulh.witness rfl okInteger28 ?_
  refine CheckedForms.cons Forms.SubtractPointer.Subp.witness rfl okInteger29 ?_
  refine CheckedForms.cons Forms.SubtractPointer.Subps.witness rfl okInteger30 ?_
  refine CheckedForms.cons Forms.Cssc.Umax.witness rfl okInteger31 ?_
  refine CheckedForms.cons Forms.Cssc.Umin.witness rfl okInteger32 ?_
  refine CheckedForms.cons Forms.FlagManipulate.Xaflag.witness rfl okInteger33 ?_
  exact CheckedForms.nil

end
end IsaWitness.Std.Cycle.Proof

