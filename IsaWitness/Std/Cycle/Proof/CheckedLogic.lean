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

@[expose] def indexOfLogic {f : Form} (_ : FormWitness f) : Form := f

private theorem okLogic0 : SimpleErrorForm Forms.AddressRelative.Adr.witness :=
  ⟨by decide +kernel, by error_order_cases⟩

private theorem okLogic1 : SimpleErrorForm Forms.AddressRelative.Adrp.witness :=
  ⟨by decide +kernel, by error_order_cases⟩

private theorem okLogic2 : SimpleErrorForm Forms.LogicalImm.And.witness :=
  ⟨by decide +kernel, by error_order_cases⟩

private theorem okLogic3 : SimpleErrorForm Forms.LogicalImm.Ands.witness :=
  ⟨by decide +kernel, by error_order_cases⟩

private theorem okLogic4 : SimpleErrorForm Forms.LogicalImm.Eor.witness :=
  ⟨by decide +kernel, by error_order_cases⟩

private theorem okLogic5 : SimpleErrorForm Forms.LogicalImm.Orr.witness :=
  ⟨by decide +kernel, by error_order_cases⟩

private theorem okLogic6 : SimpleErrorForm Forms.LogicalShift.And.witness :=
  ⟨by decide +kernel, by error_order_cases⟩

private theorem okLogic7 : SimpleErrorForm Forms.LogicalShift.Ands.witness :=
  ⟨by decide +kernel, by error_order_cases⟩

private theorem okLogic8 : SimpleErrorForm Forms.LogicalShift.Bic.witness :=
  ⟨by decide +kernel, by error_order_cases⟩

private theorem okLogic9 : SimpleErrorForm Forms.LogicalShift.Bics.witness :=
  ⟨by decide +kernel, by error_order_cases⟩

private theorem okLogic10 : SimpleErrorForm Forms.LogicalShift.Eon.witness :=
  ⟨by decide +kernel, by error_order_cases⟩

private theorem okLogic11 : SimpleErrorForm Forms.LogicalShift.Eor.witness :=
  ⟨by decide +kernel, by error_order_cases⟩

private theorem okLogic12 : SimpleErrorForm Forms.LogicalShift.Orn.witness :=
  ⟨by decide +kernel, by error_order_cases⟩

private theorem okLogic13 : SimpleErrorForm Forms.LogicalShift.Orr.witness :=
  ⟨by decide +kernel, by error_order_cases⟩

private theorem okLogic14 : SimpleErrorForm Forms.VariableShift.Asrv.witness :=
  ⟨by decide +kernel, by error_order_cases⟩

private theorem okLogic15 : SimpleErrorForm Forms.VariableShift.Lslv.witness :=
  ⟨by decide +kernel, by error_order_cases⟩

private theorem okLogic16 : SimpleErrorForm Forms.VariableShift.Lsrv.witness :=
  ⟨by decide +kernel, by error_order_cases⟩

private theorem okLogic17 : SimpleErrorForm Forms.VariableShift.Rorv.witness :=
  ⟨by decide +kernel, by error_order_cases⟩

private theorem okLogic18 : SimpleErrorForm Forms.Bitfield.Bfm.witness :=
  ⟨by decide +kernel, by error_order_cases⟩

private theorem okLogic19 : SimpleErrorForm Forms.Bitfield.Sbfm.witness :=
  ⟨by decide +kernel, by error_order_cases⟩

private theorem okLogic20 : SimpleErrorForm Forms.Bitfield.Ubfm.witness :=
  ⟨by decide +kernel, by error_order_cases⟩

private theorem okLogic21 : SimpleErrorForm Forms.LeadingCount.Cls.witness :=
  ⟨by decide +kernel, by error_order_cases⟩

private theorem okLogic22 : SimpleErrorForm Forms.LeadingCount.Clz.witness :=
  ⟨by decide +kernel, by error_order_cases⟩

private theorem okLogic23 : SimpleErrorForm Forms.Extract.Extr.witness :=
  ⟨by decide +kernel, by error_order_cases⟩

private theorem okLogic24 : SimpleErrorForm Forms.MoveWide.Movk.witness :=
  ⟨by decide +kernel, by error_order_cases⟩

private theorem okLogic25 : SimpleErrorForm Forms.MoveWide.Movn.witness :=
  ⟨by decide +kernel, by error_order_cases⟩

private theorem okLogic26 : SimpleErrorForm Forms.MoveWide.Movz.witness :=
  ⟨by decide +kernel, by error_order_cases⟩

private theorem okLogic27 : SimpleErrorForm Forms.Reversal.Rbit.witness :=
  ⟨by decide +kernel, by error_order_cases⟩

private theorem okLogic28 : SimpleErrorForm Forms.Reversal.Rev.witness :=
  ⟨by decide +kernel, by error_order_cases⟩

private theorem okLogic29 : SimpleErrorForm Forms.Reversal.Rev16.witness :=
  ⟨by decide +kernel, by error_order_cases⟩

private theorem okLogic30 : SimpleErrorForm Forms.Reversal.Rev32.witness :=
  ⟨by decide +kernel, by error_order_cases⟩

@[expose] noncomputable def formsLogic : List Form :=
  [indexOfLogic Forms.AddressRelative.Adr.witness,
   indexOfLogic Forms.AddressRelative.Adrp.witness,
   indexOfLogic Forms.LogicalImm.And.witness,
   indexOfLogic Forms.LogicalImm.Ands.witness,
   indexOfLogic Forms.LogicalImm.Eor.witness,
   indexOfLogic Forms.LogicalImm.Orr.witness,
   indexOfLogic Forms.LogicalShift.And.witness,
   indexOfLogic Forms.LogicalShift.Ands.witness,
   indexOfLogic Forms.LogicalShift.Bic.witness,
   indexOfLogic Forms.LogicalShift.Bics.witness,
   indexOfLogic Forms.LogicalShift.Eon.witness,
   indexOfLogic Forms.LogicalShift.Eor.witness,
   indexOfLogic Forms.LogicalShift.Orn.witness,
   indexOfLogic Forms.LogicalShift.Orr.witness,
   indexOfLogic Forms.VariableShift.Asrv.witness,
   indexOfLogic Forms.VariableShift.Lslv.witness,
   indexOfLogic Forms.VariableShift.Lsrv.witness,
   indexOfLogic Forms.VariableShift.Rorv.witness,
   indexOfLogic Forms.Bitfield.Bfm.witness,
   indexOfLogic Forms.Bitfield.Sbfm.witness,
   indexOfLogic Forms.Bitfield.Ubfm.witness,
   indexOfLogic Forms.LeadingCount.Cls.witness,
   indexOfLogic Forms.LeadingCount.Clz.witness,
   indexOfLogic Forms.Extract.Extr.witness,
   indexOfLogic Forms.MoveWide.Movk.witness,
   indexOfLogic Forms.MoveWide.Movn.witness,
   indexOfLogic Forms.MoveWide.Movz.witness,
   indexOfLogic Forms.Reversal.Rbit.witness,
   indexOfLogic Forms.Reversal.Rev.witness,
   indexOfLogic Forms.Reversal.Rev16.witness,
   indexOfLogic Forms.Reversal.Rev32.witness]

theorem checkedLogic : CheckedForms formsLogic := by
  refine CheckedForms.cons Forms.AddressRelative.Adr.witness rfl okLogic0 ?_
  refine CheckedForms.cons Forms.AddressRelative.Adrp.witness rfl okLogic1 ?_
  refine CheckedForms.cons Forms.LogicalImm.And.witness rfl okLogic2 ?_
  refine CheckedForms.cons Forms.LogicalImm.Ands.witness rfl okLogic3 ?_
  refine CheckedForms.cons Forms.LogicalImm.Eor.witness rfl okLogic4 ?_
  refine CheckedForms.cons Forms.LogicalImm.Orr.witness rfl okLogic5 ?_
  refine CheckedForms.cons Forms.LogicalShift.And.witness rfl okLogic6 ?_
  refine CheckedForms.cons Forms.LogicalShift.Ands.witness rfl okLogic7 ?_
  refine CheckedForms.cons Forms.LogicalShift.Bic.witness rfl okLogic8 ?_
  refine CheckedForms.cons Forms.LogicalShift.Bics.witness rfl okLogic9 ?_
  refine CheckedForms.cons Forms.LogicalShift.Eon.witness rfl okLogic10 ?_
  refine CheckedForms.cons Forms.LogicalShift.Eor.witness rfl okLogic11 ?_
  refine CheckedForms.cons Forms.LogicalShift.Orn.witness rfl okLogic12 ?_
  refine CheckedForms.cons Forms.LogicalShift.Orr.witness rfl okLogic13 ?_
  refine CheckedForms.cons Forms.VariableShift.Asrv.witness rfl okLogic14 ?_
  refine CheckedForms.cons Forms.VariableShift.Lslv.witness rfl okLogic15 ?_
  refine CheckedForms.cons Forms.VariableShift.Lsrv.witness rfl okLogic16 ?_
  refine CheckedForms.cons Forms.VariableShift.Rorv.witness rfl okLogic17 ?_
  refine CheckedForms.cons Forms.Bitfield.Bfm.witness rfl okLogic18 ?_
  refine CheckedForms.cons Forms.Bitfield.Sbfm.witness rfl okLogic19 ?_
  refine CheckedForms.cons Forms.Bitfield.Ubfm.witness rfl okLogic20 ?_
  refine CheckedForms.cons Forms.LeadingCount.Cls.witness rfl okLogic21 ?_
  refine CheckedForms.cons Forms.LeadingCount.Clz.witness rfl okLogic22 ?_
  refine CheckedForms.cons Forms.Extract.Extr.witness rfl okLogic23 ?_
  refine CheckedForms.cons Forms.MoveWide.Movk.witness rfl okLogic24 ?_
  refine CheckedForms.cons Forms.MoveWide.Movn.witness rfl okLogic25 ?_
  refine CheckedForms.cons Forms.MoveWide.Movz.witness rfl okLogic26 ?_
  refine CheckedForms.cons Forms.Reversal.Rbit.witness rfl okLogic27 ?_
  refine CheckedForms.cons Forms.Reversal.Rev.witness rfl okLogic28 ?_
  refine CheckedForms.cons Forms.Reversal.Rev16.witness rfl okLogic29 ?_
  refine CheckedForms.cons Forms.Reversal.Rev32.witness rfl okLogic30 ?_
  exact CheckedForms.nil

end
end IsaWitness.Std.Cycle.Proof

