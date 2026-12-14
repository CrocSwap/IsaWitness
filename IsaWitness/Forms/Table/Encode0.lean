/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Kit.Encode
public import IsaWitness.Forms.AddSubCarry.Table0
public import IsaWitness.Forms.AddSubExtend.Table0
public import IsaWitness.Forms.AddSubImm.Table0
public import IsaWitness.Forms.AddSubShift.Table0
public import IsaWitness.Forms.AddressRelative.Table0
public import IsaWitness.Forms.Bitfield.Table0
public import IsaWitness.Forms.Branch.Table0
public import IsaWitness.Forms.Conditional.Table0
public import IsaWitness.Forms.Crc.Table0
public import IsaWitness.Forms.Crypto.Table0
public import IsaWitness.Forms.Cssc.Table0
public import IsaWitness.Forms.FlagManipulate.Table0
public import IsaWitness.Forms.IntegerPac.Table0
public import IsaWitness.Forms.LeadingCount.Table0
public import IsaWitness.Forms.LoadStore.Table0
public import IsaWitness.Forms.LoadStore.Table1
public import IsaWitness.Forms.LogicalImm.Table0
public import IsaWitness.Forms.LogicalShift.Table0
public import IsaWitness.Forms.System.Table0
public import IsaWitness.Forms.VariableShift.Table0
public import IsaWitness.Forms.VectorArithmetic.Table0
public import IsaWitness.Forms.VectorArithmetic.Table1
public import IsaWitness.Forms.VectorArithmetic.Table2
public import IsaWitness.Forms.VectorLogical.Table0
public import IsaWitness.Forms.VectorTransfer.Table0

set_option autoImplicit false
namespace IsaWitness.Forms.Table.Encode0
open IsaWitness.Std IsaWitness.Forms.Impl IsaWitness.Forms.Kit.Encode

public section
theorem e0_0 : EncValid Forms.Cssc.Abs.data := by enc_valid
theorem e0_1 : EncValid Forms.VectorArithmetic.AbsScalar.data := by enc_valid
theorem e0_2 : EncValid Forms.VectorArithmetic.AbsVector.data := by enc_valid
theorem e0_3 : EncValid Forms.VectorArithmetic.NegScalar.data := by enc_valid
theorem e0_4 : EncValid Forms.VectorArithmetic.NegVector.data := by enc_valid
theorem e0_5 : EncValid Forms.AddSubCarry.Adc.data := by enc_valid
theorem e0_6 : EncValid Forms.AddSubCarry.Adcs.data := by enc_valid
theorem e0_7 : EncValid Forms.AddSubCarry.Sbc.data := by enc_valid
theorem e0_8 : EncValid Forms.AddSubCarry.Sbcs.data := by enc_valid
theorem e0_9 : EncValid Forms.VectorArithmetic.AddScalar.data := by enc_valid
theorem e0_10 : EncValid Forms.VectorArithmetic.AddVector.data := by enc_valid
theorem e0_11 : EncValid Forms.VectorArithmetic.SubScalar.data := by enc_valid
theorem e0_12 : EncValid Forms.VectorArithmetic.SubVector.data := by enc_valid
theorem e0_13 : EncValid Forms.AddSubShift.Add.data := by enc_valid
theorem e0_14 : EncValid Forms.AddSubShift.Adds.data := by enc_valid
theorem e0_15 : EncValid Forms.AddSubShift.Sub.data := by enc_valid
theorem e0_16 : EncValid Forms.AddSubShift.Subs.data := by enc_valid
theorem e0_17 : EncValid Forms.AddSubImm.Add.data := by enc_valid
theorem e0_18 : EncValid Forms.AddSubImm.Adds.data := by enc_valid
theorem e0_19 : EncValid Forms.AddSubImm.Sub.data := by enc_valid
theorem e0_20 : EncValid Forms.AddSubImm.Subs.data := by enc_valid
theorem e0_21 : EncValid Forms.AddSubExtend.Add.data := by enc_valid
theorem e0_22 : EncValid Forms.AddSubExtend.Adds.data := by enc_valid
theorem e0_23 : EncValid Forms.AddSubExtend.Sub.data := by enc_valid
theorem e0_24 : EncValid Forms.AddSubExtend.Subs.data := by enc_valid
theorem e0_25 : EncValid Forms.VectorArithmetic.Addhn.data := by enc_valid
theorem e0_26 : EncValid Forms.VectorArithmetic.Raddhn.data := by enc_valid
theorem e0_27 : EncValid Forms.VectorArithmetic.Rsubhn.data := by enc_valid
theorem e0_28 : EncValid Forms.VectorArithmetic.Subhn.data := by enc_valid
theorem e0_29 : EncValid Forms.VectorArithmetic.AddpVector.data := by enc_valid
theorem e0_30 : EncValid Forms.VectorArithmetic.AddpScalar.data := by enc_valid
theorem e0_31 : EncValid Forms.VectorArithmetic.Addv.data := by enc_valid
theorem e0_32 : EncValid Forms.AddressRelative.Adr.data := by enc_valid
theorem e0_33 : EncValid Forms.AddressRelative.Adrp.data := by enc_valid
theorem e0_34 : EncValid Forms.Crypto.AESD.data := by enc_valid
theorem e0_35 : EncValid Forms.Crypto.AESE.data := by enc_valid
theorem e0_36 : EncValid Forms.Crypto.AESIMC.data := by enc_valid
theorem e0_37 : EncValid Forms.Crypto.AESMC.data := by enc_valid
theorem e0_38 : EncValid Forms.LogicalImm.And.data := by enc_valid
theorem e0_39 : EncValid Forms.LogicalImm.Ands.data := by enc_valid
theorem e0_40 : EncValid Forms.LogicalImm.Eor.data := by enc_valid
theorem e0_41 : EncValid Forms.LogicalImm.Orr.data := by enc_valid
theorem e0_42 : EncValid Forms.VectorLogical.And.data := by enc_valid
theorem e0_43 : EncValid Forms.VectorLogical.BicReg.data := by enc_valid
theorem e0_44 : EncValid Forms.VectorLogical.Orn.data := by enc_valid
theorem e0_45 : EncValid Forms.VectorLogical.OrrReg.data := by enc_valid
theorem e0_46 : EncValid Forms.LogicalShift.And.data := by enc_valid
theorem e0_47 : EncValid Forms.LogicalShift.Ands.data := by enc_valid
theorem e0_48 : EncValid Forms.LogicalShift.Bic.data := by enc_valid
theorem e0_49 : EncValid Forms.LogicalShift.Bics.data := by enc_valid
theorem e0_50 : EncValid Forms.LogicalShift.Eon.data := by enc_valid
theorem e0_51 : EncValid Forms.LogicalShift.Eor.data := by enc_valid
theorem e0_52 : EncValid Forms.LogicalShift.Orn.data := by enc_valid
theorem e0_53 : EncValid Forms.LogicalShift.Orr.data := by enc_valid
theorem e0_54 : EncValid Forms.VariableShift.Asrv.data := by enc_valid
theorem e0_55 : EncValid Forms.VariableShift.Lslv.data := by enc_valid
theorem e0_56 : EncValid Forms.VariableShift.Lsrv.data := by enc_valid
theorem e0_57 : EncValid Forms.VariableShift.Rorv.data := by enc_valid
theorem e0_58 : EncValid Forms.IntegerPac.Autda.data := by enc_valid
theorem e0_59 : EncValid Forms.IntegerPac.Autdb.data := by enc_valid
theorem e0_60 : EncValid Forms.IntegerPac.Autia.data := by enc_valid
theorem e0_61 : EncValid Forms.System.Autia.data := by enc_valid
theorem e0_62 : EncValid Forms.IntegerPac.Autib.data := by enc_valid
theorem e0_63 : EncValid Forms.System.Autib.data := by enc_valid
theorem e0_64 : EncValid Forms.FlagManipulate.Axflag.data := by enc_valid
theorem e0_65 : EncValid Forms.Branch.B.data := by enc_valid
theorem e0_66 : EncValid Forms.Branch.BL.data := by enc_valid
theorem e0_67 : EncValid Forms.Branch.BCond.data := by enc_valid
theorem e0_68 : EncValid Forms.Branch.BCCond.data := by enc_valid
theorem e0_69 : EncValid Forms.Crypto.BCAX.data := by enc_valid
theorem e0_70 : EncValid Forms.Bitfield.Bfm.data := by enc_valid
theorem e0_71 : EncValid Forms.Bitfield.Sbfm.data := by enc_valid
theorem e0_72 : EncValid Forms.Bitfield.Ubfm.data := by enc_valid
theorem e0_73 : EncValid Forms.VectorLogical.BicImm.data := by enc_valid
theorem e0_74 : EncValid Forms.VectorLogical.Movi.data := by enc_valid
theorem e0_75 : EncValid Forms.VectorLogical.Mvni.data := by enc_valid
theorem e0_76 : EncValid Forms.VectorLogical.OrrImm.data := by enc_valid
theorem e0_77 : EncValid Forms.VectorLogical.Bif.data := by enc_valid
theorem e0_78 : EncValid Forms.VectorLogical.Bit.data := by enc_valid
theorem e0_79 : EncValid Forms.VectorLogical.Bsl.data := by enc_valid
theorem e0_80 : EncValid Forms.VectorLogical.Eor.data := by enc_valid
theorem e0_81 : EncValid Forms.Branch.BLR.data := by enc_valid
theorem e0_82 : EncValid Forms.Branch.BLRA.data := by enc_valid
theorem e0_83 : EncValid Forms.Branch.BR.data := by enc_valid
theorem e0_84 : EncValid Forms.Branch.BRA.data := by enc_valid
theorem e0_85 : EncValid Forms.Branch.RET.data := by enc_valid
theorem e0_86 : EncValid Forms.Branch.RETA.data := by enc_valid
theorem e0_87 : EncValid Forms.System.Brk.data := by enc_valid
theorem e0_88 : EncValid Forms.Branch.BTI.data := by enc_valid
theorem e0_89 : EncValid Forms.System.Chkfeat.data := by enc_valid
theorem e0_90 : EncValid Forms.System.Clrbhb.data := by enc_valid
theorem e0_91 : EncValid Forms.System.Csdb.data := by enc_valid
theorem e0_92 : EncValid Forms.System.Dgh.data := by enc_valid
theorem e0_93 : EncValid Forms.System.Esb.data := by enc_valid
theorem e0_94 : EncValid Forms.Branch.GCSB.data := by enc_valid
theorem e0_95 : EncValid Forms.System.Hint.data := ⟨by enc_mask, by enc_inj, by
  enc_onto
  have hraw : Forms.System.Hint.raw (w.extractLsb' 8 4) (w.extractLsb' 5 3) = w := by
    have h1 : w.extractLsb' 12 20 = 872498#20 := extract_of_and (lo := 12) (len := 20) hw rfl
    have h2 : w.extractLsb' 0 5 = 31#5 := extract_of_and (lo := 0) (len := 5) hw rfl
    change 872498#20 +++ w.extractLsb' 8 4 +++ w.extractLsb' 5 3 +++ 31#5 = w
    rw [← h1, ← h2]
    exact (append_congr (append_congr (extract_append_extract (lo := 8) (m := 20) (n := 4) w) rfl)
      rfl).trans ((append_congr (extract_append_extract (lo := 5) (m := 24) (n := 3) w) rfl).trans
      ((extract_append_extract (lo := 0) (m := 27) (n := 5) w).trans (extract_full w)))
  exact List.all_eq_true.mpr (fun c hc => bne_iff_ne.mpr (by rw [hraw]; exact hres c hc))⟩
theorem e0_96 : EncValid Forms.System.Nop.data := by enc_valid
theorem e0_97 : EncValid Forms.System.Psb.data := by enc_valid
theorem e0_98 : EncValid Forms.System.Sev.data := by enc_valid
theorem e0_99 : EncValid Forms.System.Sevl.data := by enc_valid
theorem e0_100 : EncValid Forms.System.Tsb.data := by enc_valid
theorem e0_101 : EncValid Forms.System.Wfe.data := by enc_valid
theorem e0_102 : EncValid Forms.System.Wfi.data := by enc_valid
theorem e0_103 : EncValid Forms.System.Yield.data := by enc_valid
theorem e0_104 : EncValid Forms.LoadStore.Atomic.CAS.data := by enc_valid
theorem e0_105 : EncValid Forms.LoadStore.Atomic.CASB.data := by enc_valid
theorem e0_106 : EncValid Forms.LoadStore.Atomic.CASH.data := by enc_valid
theorem e0_107 : EncValid Forms.Branch.CBNZ.data := by enc_valid
theorem e0_108 : EncValid Forms.Branch.CBZ.data := by enc_valid
theorem e0_109 : EncValid Forms.Conditional.CcmnReg.data := by enc_valid
theorem e0_110 : EncValid Forms.Conditional.CcmpReg.data := by enc_valid
theorem e0_111 : EncValid Forms.Conditional.CcmnImm.data := by enc_valid
theorem e0_112 : EncValid Forms.Conditional.CcmpImm.data := by enc_valid
theorem e0_113 : EncValid Forms.FlagManipulate.Cfinv.data := by enc_valid
theorem e0_114 : EncValid Forms.VectorArithmetic.Cls.data := by enc_valid
theorem e0_115 : EncValid Forms.VectorArithmetic.Clz.data := by enc_valid
theorem e0_116 : EncValid Forms.LeadingCount.Cls.data := by enc_valid
theorem e0_117 : EncValid Forms.LeadingCount.Clz.data := by enc_valid
theorem e0_118 : EncValid Forms.VectorArithmetic.CmeqZeroScalar.data := by enc_valid
theorem e0_119 : EncValid Forms.VectorArithmetic.CmeqZero.data := by enc_valid
theorem e0_120 : EncValid Forms.VectorArithmetic.CmgeZeroScalar.data := by enc_valid
theorem e0_121 : EncValid Forms.VectorArithmetic.CmgeZero.data := by enc_valid
theorem e0_122 : EncValid Forms.VectorArithmetic.CmgtZeroScalar.data := by enc_valid
theorem e0_123 : EncValid Forms.VectorArithmetic.CmgtZero.data := by enc_valid
theorem e0_124 : EncValid Forms.VectorArithmetic.CmleZeroScalar.data := by enc_valid
theorem e0_125 : EncValid Forms.VectorArithmetic.CmleZero.data := by enc_valid
theorem e0_126 : EncValid Forms.VectorArithmetic.CmeqRegScalar.data := by enc_valid
theorem e0_127 : EncValid Forms.VectorArithmetic.CmeqReg.data := by enc_valid
theorem e0_128 : EncValid Forms.VectorArithmetic.CmtstScalar.data := by enc_valid
theorem e0_129 : EncValid Forms.VectorArithmetic.Cmtst.data := by enc_valid
theorem e0_130 : EncValid Forms.VectorArithmetic.CmgeRegScalar.data := by enc_valid
theorem e0_131 : EncValid Forms.VectorArithmetic.CmgeReg.data := by enc_valid
theorem e0_132 : EncValid Forms.VectorArithmetic.CmgtRegScalar.data := by enc_valid
theorem e0_133 : EncValid Forms.VectorArithmetic.CmgtReg.data := by enc_valid
theorem e0_134 : EncValid Forms.VectorArithmetic.CmhiScalar.data := by enc_valid
theorem e0_135 : EncValid Forms.VectorArithmetic.Cmhi.data := by enc_valid
theorem e0_136 : EncValid Forms.VectorArithmetic.CmhsScalar.data := by enc_valid
theorem e0_137 : EncValid Forms.VectorArithmetic.Cmhs.data := by enc_valid
theorem e0_138 : EncValid Forms.VectorArithmetic.CmltZeroScalar.data := by enc_valid
theorem e0_139 : EncValid Forms.VectorArithmetic.CmltZero.data := by enc_valid
theorem e0_140 : EncValid Forms.Cssc.Cnt.data := by enc_valid
theorem e0_141 : EncValid Forms.VectorArithmetic.Cnt.data := by enc_valid
theorem e0_142 : EncValid Forms.Crc.Crc32.data := by enc_valid
theorem e0_143 : EncValid Forms.Crc.Crc32c.data := by enc_valid
theorem e0_144 : EncValid Forms.Conditional.Csel.data := by enc_valid
theorem e0_145 : EncValid Forms.Conditional.Csinc.data := by enc_valid
theorem e0_146 : EncValid Forms.Conditional.Csinv.data := by enc_valid
theorem e0_147 : EncValid Forms.Conditional.Csneg.data := by enc_valid
theorem e0_148 : EncValid Forms.Cssc.Ctz.data := by enc_valid
theorem e0_149 : EncValid Forms.System.Dmb.data := by enc_valid
theorem e0_150 : EncValid Forms.Branch.DRPS.data := by enc_valid
theorem e0_151 : EncValid Forms.System.Dsb.data := by enc_valid
theorem e0_152 : EncValid Forms.System.DsbNxs.data := by enc_valid
theorem e0_153 : EncValid Forms.VectorTransfer.DupScalar.data := by enc_valid
theorem e0_154 : EncValid Forms.VectorTransfer.DupVector.data := by enc_valid

end
end IsaWitness.Forms.Table.Encode0
