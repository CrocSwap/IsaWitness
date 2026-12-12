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

@[expose] def indexOfAddSub {f : Form} (_ : FormWitness f) : Form := f

private theorem okAddSub0 : SimpleErrorForm Forms.AddSubCarry.Adc.witness :=
  ⟨by decide +kernel, by error_order_cases⟩

private theorem okAddSub1 : SimpleErrorForm Forms.AddSubCarry.Adcs.witness :=
  ⟨by decide +kernel, by error_order_cases⟩

private theorem okAddSub2 : SimpleErrorForm Forms.AddSubCarry.Sbc.witness :=
  ⟨by decide +kernel, by error_order_cases⟩

private theorem okAddSub3 : SimpleErrorForm Forms.AddSubCarry.Sbcs.witness :=
  ⟨by decide +kernel, by error_order_cases⟩

private theorem okAddSub4 : SimpleErrorForm Forms.AddSubShift.Add.witness :=
  ⟨by decide +kernel, by error_order_cases⟩

private theorem okAddSub5 : SimpleErrorForm Forms.AddSubShift.Adds.witness :=
  ⟨by decide +kernel, by error_order_cases⟩

private theorem okAddSub6 : SimpleErrorForm Forms.AddSubShift.Sub.witness :=
  ⟨by decide +kernel, by error_order_cases⟩

private theorem okAddSub7 : SimpleErrorForm Forms.AddSubShift.Subs.witness :=
  ⟨by decide +kernel, by error_order_cases⟩

private theorem okAddSub8 : SimpleErrorForm Forms.AddSubImm.Add.witness :=
  ⟨by decide +kernel, by error_order_cases⟩

private theorem okAddSub9 : SimpleErrorForm Forms.AddSubImm.Adds.witness :=
  ⟨by decide +kernel, by error_order_cases⟩

private theorem okAddSub10 : SimpleErrorForm Forms.AddSubImm.Sub.witness :=
  ⟨by decide +kernel, by error_order_cases⟩

private theorem okAddSub11 : SimpleErrorForm Forms.AddSubImm.Subs.witness :=
  ⟨by decide +kernel, by error_order_cases⟩

private theorem okAddSub12 : SimpleErrorForm Forms.AddSubExtend.Add.witness :=
  ⟨by decide +kernel, by error_order_cases⟩

private theorem okAddSub13 : SimpleErrorForm Forms.AddSubExtend.Adds.witness :=
  ⟨by decide +kernel, by error_order_cases⟩

private theorem okAddSub14 : SimpleErrorForm Forms.AddSubExtend.Sub.witness :=
  ⟨by decide +kernel, by error_order_cases⟩

private theorem okAddSub15 : SimpleErrorForm Forms.AddSubExtend.Subs.witness :=
  ⟨by decide +kernel, by error_order_cases⟩

@[expose] noncomputable def formsAddSub : List Form :=
  [indexOfAddSub Forms.AddSubCarry.Adc.witness,
   indexOfAddSub Forms.AddSubCarry.Adcs.witness,
   indexOfAddSub Forms.AddSubCarry.Sbc.witness,
   indexOfAddSub Forms.AddSubCarry.Sbcs.witness,
   indexOfAddSub Forms.AddSubShift.Add.witness,
   indexOfAddSub Forms.AddSubShift.Adds.witness,
   indexOfAddSub Forms.AddSubShift.Sub.witness,
   indexOfAddSub Forms.AddSubShift.Subs.witness,
   indexOfAddSub Forms.AddSubImm.Add.witness,
   indexOfAddSub Forms.AddSubImm.Adds.witness,
   indexOfAddSub Forms.AddSubImm.Sub.witness,
   indexOfAddSub Forms.AddSubImm.Subs.witness,
   indexOfAddSub Forms.AddSubExtend.Add.witness,
   indexOfAddSub Forms.AddSubExtend.Adds.witness,
   indexOfAddSub Forms.AddSubExtend.Sub.witness,
   indexOfAddSub Forms.AddSubExtend.Subs.witness]

theorem checkedAddSub : CheckedForms formsAddSub := by
  refine CheckedForms.cons Forms.AddSubCarry.Adc.witness rfl okAddSub0 ?_
  refine CheckedForms.cons Forms.AddSubCarry.Adcs.witness rfl okAddSub1 ?_
  refine CheckedForms.cons Forms.AddSubCarry.Sbc.witness rfl okAddSub2 ?_
  refine CheckedForms.cons Forms.AddSubCarry.Sbcs.witness rfl okAddSub3 ?_
  refine CheckedForms.cons Forms.AddSubShift.Add.witness rfl okAddSub4 ?_
  refine CheckedForms.cons Forms.AddSubShift.Adds.witness rfl okAddSub5 ?_
  refine CheckedForms.cons Forms.AddSubShift.Sub.witness rfl okAddSub6 ?_
  refine CheckedForms.cons Forms.AddSubShift.Subs.witness rfl okAddSub7 ?_
  refine CheckedForms.cons Forms.AddSubImm.Add.witness rfl okAddSub8 ?_
  refine CheckedForms.cons Forms.AddSubImm.Adds.witness rfl okAddSub9 ?_
  refine CheckedForms.cons Forms.AddSubImm.Sub.witness rfl okAddSub10 ?_
  refine CheckedForms.cons Forms.AddSubImm.Subs.witness rfl okAddSub11 ?_
  refine CheckedForms.cons Forms.AddSubExtend.Add.witness rfl okAddSub12 ?_
  refine CheckedForms.cons Forms.AddSubExtend.Adds.witness rfl okAddSub13 ?_
  refine CheckedForms.cons Forms.AddSubExtend.Sub.witness rfl okAddSub14 ?_
  refine CheckedForms.cons Forms.AddSubExtend.Subs.witness rfl okAddSub15 ?_
  exact CheckedForms.nil

end
end IsaWitness.Std.Cycle.Proof

