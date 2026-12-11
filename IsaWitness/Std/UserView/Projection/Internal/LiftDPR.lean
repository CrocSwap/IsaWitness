/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.UserView.Liftable
public import IsaWitness.Std.Forms.AddSubCarry.Bundle
public import IsaWitness.Std.Forms.AddSubExtend.Bundle
public import IsaWitness.Std.Forms.AddSubShift.Bundle
public import IsaWitness.Std.Forms.Conditional.Bundle
public import IsaWitness.Std.Forms.Crc.Bundle
public import IsaWitness.Std.Forms.Cssc.Bundle
public import IsaWitness.Std.Forms.Divide.Bundle
public import IsaWitness.Std.Forms.FlagManipulate.Bundle
public import IsaWitness.Std.Forms.LeadingCount.Bundle
public import IsaWitness.Std.Forms.LogicalShift.Bundle
public import IsaWitness.Std.Forms.Multiply.Bundle
public import IsaWitness.Std.Forms.MultiplySubLong.Bundle
public import IsaWitness.Std.Forms.Reversal.Bundle
public import IsaWitness.Std.Forms.SubtractPointer.Bundle
public import IsaWitness.Std.Forms.VariableShift.Bundle

@[expose] public section

/-! DataProcReg: every generated bundle is liftable under `v1Profile` (kernel-checked). -/
open IsaWitness.Std IsaWitness.Std.UserView
namespace IsaWitness.Std.UserView.LiftDPR
theorem addsubcarry_adcs_liftable : liftable v1Profile IsaWitness.Std.Forms.AddSubCarry.Adcs.spec IsaWitness.Std.Forms.AddSubCarry.Adcs.effects = true := by decide +kernel
theorem addsubcarry_adc_liftable : liftable v1Profile IsaWitness.Std.Forms.AddSubCarry.Adc.spec IsaWitness.Std.Forms.AddSubCarry.Adc.effects = true := by decide +kernel
theorem addsubcarry_sbcs_liftable : liftable v1Profile IsaWitness.Std.Forms.AddSubCarry.Sbcs.spec IsaWitness.Std.Forms.AddSubCarry.Sbcs.effects = true := by decide +kernel
theorem addsubcarry_sbc_liftable : liftable v1Profile IsaWitness.Std.Forms.AddSubCarry.Sbc.spec IsaWitness.Std.Forms.AddSubCarry.Sbc.effects = true := by decide +kernel
theorem addsubextend_adds_liftable : liftable v1Profile IsaWitness.Std.Forms.AddSubExtend.Adds.spec IsaWitness.Std.Forms.AddSubExtend.Adds.effects = true := by decide +kernel
theorem addsubextend_add_liftable : liftable v1Profile IsaWitness.Std.Forms.AddSubExtend.Add.spec IsaWitness.Std.Forms.AddSubExtend.Add.effects = true := by decide +kernel
theorem addsubextend_subs_liftable : liftable v1Profile IsaWitness.Std.Forms.AddSubExtend.Subs.spec IsaWitness.Std.Forms.AddSubExtend.Subs.effects = true := by decide +kernel
theorem addsubextend_sub_liftable : liftable v1Profile IsaWitness.Std.Forms.AddSubExtend.Sub.spec IsaWitness.Std.Forms.AddSubExtend.Sub.effects = true := by decide +kernel
theorem addsubshift_adds_liftable : liftable v1Profile IsaWitness.Std.Forms.AddSubShift.Adds.spec IsaWitness.Std.Forms.AddSubShift.Adds.effects = true := by decide +kernel
theorem addsubshift_add_liftable : liftable v1Profile IsaWitness.Std.Forms.AddSubShift.Add.spec IsaWitness.Std.Forms.AddSubShift.Add.effects = true := by decide +kernel
theorem addsubshift_subs_liftable : liftable v1Profile IsaWitness.Std.Forms.AddSubShift.Subs.spec IsaWitness.Std.Forms.AddSubShift.Subs.effects = true := by decide +kernel
theorem addsubshift_sub_liftable : liftable v1Profile IsaWitness.Std.Forms.AddSubShift.Sub.spec IsaWitness.Std.Forms.AddSubShift.Sub.effects = true := by decide +kernel
theorem conditional_ccmnimm_liftable : liftable v1Profile IsaWitness.Std.Forms.Conditional.CcmnImm.spec IsaWitness.Std.Forms.Conditional.CcmnImm.effects = true := by decide +kernel
theorem conditional_ccmnreg_liftable : liftable v1Profile IsaWitness.Std.Forms.Conditional.CcmnReg.spec IsaWitness.Std.Forms.Conditional.CcmnReg.effects = true := by decide +kernel
theorem conditional_ccmpimm_liftable : liftable v1Profile IsaWitness.Std.Forms.Conditional.CcmpImm.spec IsaWitness.Std.Forms.Conditional.CcmpImm.effects = true := by decide +kernel
theorem conditional_ccmpreg_liftable : liftable v1Profile IsaWitness.Std.Forms.Conditional.CcmpReg.spec IsaWitness.Std.Forms.Conditional.CcmpReg.effects = true := by decide +kernel
theorem conditional_csel_liftable : liftable v1Profile IsaWitness.Std.Forms.Conditional.Csel.spec IsaWitness.Std.Forms.Conditional.Csel.effects = true := by decide +kernel
theorem conditional_csinc_liftable : liftable v1Profile IsaWitness.Std.Forms.Conditional.Csinc.spec IsaWitness.Std.Forms.Conditional.Csinc.effects = true := by decide +kernel
theorem conditional_csinv_liftable : liftable v1Profile IsaWitness.Std.Forms.Conditional.Csinv.spec IsaWitness.Std.Forms.Conditional.Csinv.effects = true := by decide +kernel
theorem conditional_csneg_liftable : liftable v1Profile IsaWitness.Std.Forms.Conditional.Csneg.spec IsaWitness.Std.Forms.Conditional.Csneg.effects = true := by decide +kernel
theorem crc_crc32c_liftable : liftable v1Profile IsaWitness.Std.Forms.Crc.Crc32c.spec IsaWitness.Std.Forms.Crc.Crc32c.effects = true := by decide +kernel
theorem crc_crc32_liftable : liftable v1Profile IsaWitness.Std.Forms.Crc.Crc32.spec IsaWitness.Std.Forms.Crc.Crc32.effects = true := by decide +kernel
theorem cssc_abs_liftable : liftable v1Profile IsaWitness.Std.Forms.Cssc.Abs.spec IsaWitness.Std.Forms.Cssc.Abs.effects = true := by decide +kernel
theorem cssc_cnt_liftable : liftable v1Profile IsaWitness.Std.Forms.Cssc.Cnt.spec IsaWitness.Std.Forms.Cssc.Cnt.effects = true := by decide +kernel
theorem cssc_ctz_liftable : liftable v1Profile IsaWitness.Std.Forms.Cssc.Ctz.spec IsaWitness.Std.Forms.Cssc.Ctz.effects = true := by decide +kernel
theorem cssc_smax_liftable : liftable v1Profile IsaWitness.Std.Forms.Cssc.Smax.spec IsaWitness.Std.Forms.Cssc.Smax.effects = true := by decide +kernel
theorem cssc_smin_liftable : liftable v1Profile IsaWitness.Std.Forms.Cssc.Smin.spec IsaWitness.Std.Forms.Cssc.Smin.effects = true := by decide +kernel
theorem cssc_umax_liftable : liftable v1Profile IsaWitness.Std.Forms.Cssc.Umax.spec IsaWitness.Std.Forms.Cssc.Umax.effects = true := by decide +kernel
theorem cssc_umin_liftable : liftable v1Profile IsaWitness.Std.Forms.Cssc.Umin.spec IsaWitness.Std.Forms.Cssc.Umin.effects = true := by decide +kernel
theorem divide_sdiv_liftable : liftable v1Profile IsaWitness.Std.Forms.Divide.Sdiv.spec IsaWitness.Std.Forms.Divide.Sdiv.effects = true := by decide +kernel
theorem divide_udiv_liftable : liftable v1Profile IsaWitness.Std.Forms.Divide.Udiv.spec IsaWitness.Std.Forms.Divide.Udiv.effects = true := by decide +kernel
theorem flagmanipulate_rmif_liftable : liftable v1Profile IsaWitness.Std.Forms.FlagManipulate.Rmif.spec IsaWitness.Std.Forms.FlagManipulate.Rmif.effects = true := by decide +kernel
theorem flagmanipulate_setf_liftable : liftable v1Profile IsaWitness.Std.Forms.FlagManipulate.Setf.spec IsaWitness.Std.Forms.FlagManipulate.Setf.effects = true := by decide +kernel
theorem leadingcount_cls_liftable : liftable v1Profile IsaWitness.Std.Forms.LeadingCount.Cls.spec IsaWitness.Std.Forms.LeadingCount.Cls.effects = true := by decide +kernel
theorem leadingcount_clz_liftable : liftable v1Profile IsaWitness.Std.Forms.LeadingCount.Clz.spec IsaWitness.Std.Forms.LeadingCount.Clz.effects = true := by decide +kernel
theorem logicalshift_ands_liftable : liftable v1Profile IsaWitness.Std.Forms.LogicalShift.Ands.spec IsaWitness.Std.Forms.LogicalShift.Ands.effects = true := by decide +kernel
theorem logicalshift_and_liftable : liftable v1Profile IsaWitness.Std.Forms.LogicalShift.And.spec IsaWitness.Std.Forms.LogicalShift.And.effects = true := by decide +kernel
theorem logicalshift_bics_liftable : liftable v1Profile IsaWitness.Std.Forms.LogicalShift.Bics.spec IsaWitness.Std.Forms.LogicalShift.Bics.effects = true := by decide +kernel
theorem logicalshift_bic_liftable : liftable v1Profile IsaWitness.Std.Forms.LogicalShift.Bic.spec IsaWitness.Std.Forms.LogicalShift.Bic.effects = true := by decide +kernel
theorem logicalshift_eon_liftable : liftable v1Profile IsaWitness.Std.Forms.LogicalShift.Eon.spec IsaWitness.Std.Forms.LogicalShift.Eon.effects = true := by decide +kernel
theorem logicalshift_eor_liftable : liftable v1Profile IsaWitness.Std.Forms.LogicalShift.Eor.spec IsaWitness.Std.Forms.LogicalShift.Eor.effects = true := by decide +kernel
theorem logicalshift_orn_liftable : liftable v1Profile IsaWitness.Std.Forms.LogicalShift.Orn.spec IsaWitness.Std.Forms.LogicalShift.Orn.effects = true := by decide +kernel
theorem logicalshift_orr_liftable : liftable v1Profile IsaWitness.Std.Forms.LogicalShift.Orr.spec IsaWitness.Std.Forms.LogicalShift.Orr.effects = true := by decide +kernel
theorem multiply_madd_liftable : liftable v1Profile IsaWitness.Std.Forms.Multiply.Madd.spec IsaWitness.Std.Forms.Multiply.Madd.effects = true := by decide +kernel
theorem multiply_msub_liftable : liftable v1Profile IsaWitness.Std.Forms.Multiply.Msub.spec IsaWitness.Std.Forms.Multiply.Msub.effects = true := by decide +kernel
theorem multiply_smaddl_liftable : liftable v1Profile IsaWitness.Std.Forms.Multiply.Smaddl.spec IsaWitness.Std.Forms.Multiply.Smaddl.effects = true := by decide +kernel
theorem multiply_smulh_liftable : liftable v1Profile IsaWitness.Std.Forms.Multiply.Smulh.spec IsaWitness.Std.Forms.Multiply.Smulh.effects = true := by decide +kernel
theorem multiplysublong_smsubl_liftable : liftable v1Profile IsaWitness.Std.Forms.MultiplySubLong.Smsubl.spec IsaWitness.Std.Forms.MultiplySubLong.Smsubl.effects = true := by decide +kernel
theorem multiplysublong_umsubl_liftable : liftable v1Profile IsaWitness.Std.Forms.MultiplySubLong.Umsubl.spec IsaWitness.Std.Forms.MultiplySubLong.Umsubl.effects = true := by decide +kernel
theorem multiply_umaddl_liftable : liftable v1Profile IsaWitness.Std.Forms.Multiply.Umaddl.spec IsaWitness.Std.Forms.Multiply.Umaddl.effects = true := by decide +kernel
theorem multiply_umulh_liftable : liftable v1Profile IsaWitness.Std.Forms.Multiply.Umulh.spec IsaWitness.Std.Forms.Multiply.Umulh.effects = true := by decide +kernel
theorem reversal_rbit_liftable : liftable v1Profile IsaWitness.Std.Forms.Reversal.Rbit.spec IsaWitness.Std.Forms.Reversal.Rbit.effects = true := by decide +kernel
theorem reversal_rev16_liftable : liftable v1Profile IsaWitness.Std.Forms.Reversal.Rev16.spec IsaWitness.Std.Forms.Reversal.Rev16.effects = true := by decide +kernel
theorem reversal_rev32_liftable : liftable v1Profile IsaWitness.Std.Forms.Reversal.Rev32.spec IsaWitness.Std.Forms.Reversal.Rev32.effects = true := by decide +kernel
theorem reversal_rev_liftable : liftable v1Profile IsaWitness.Std.Forms.Reversal.Rev.spec IsaWitness.Std.Forms.Reversal.Rev.effects = true := by decide +kernel
theorem subtractpointer_subps_liftable : liftable v1Profile IsaWitness.Std.Forms.SubtractPointer.Subps.spec IsaWitness.Std.Forms.SubtractPointer.Subps.effects = true := by decide +kernel
theorem subtractpointer_subp_liftable : liftable v1Profile IsaWitness.Std.Forms.SubtractPointer.Subp.spec IsaWitness.Std.Forms.SubtractPointer.Subp.effects = true := by decide +kernel
theorem variableshift_asrv_liftable : liftable v1Profile IsaWitness.Std.Forms.VariableShift.Asrv.spec IsaWitness.Std.Forms.VariableShift.Asrv.effects = true := by decide +kernel
theorem variableshift_lslv_liftable : liftable v1Profile IsaWitness.Std.Forms.VariableShift.Lslv.spec IsaWitness.Std.Forms.VariableShift.Lslv.effects = true := by decide +kernel
theorem variableshift_lsrv_liftable : liftable v1Profile IsaWitness.Std.Forms.VariableShift.Lsrv.spec IsaWitness.Std.Forms.VariableShift.Lsrv.effects = true := by decide +kernel
theorem variableshift_rorv_liftable : liftable v1Profile IsaWitness.Std.Forms.VariableShift.Rorv.spec IsaWitness.Std.Forms.VariableShift.Rorv.effects = true := by decide +kernel
end IsaWitness.Std.UserView.LiftDPR
