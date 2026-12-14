/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Kit.Encode
public import IsaWitness.Forms.Branch.Table0
public import IsaWitness.Forms.Crypto.Table0
public import IsaWitness.Forms.Cssc.Table0
public import IsaWitness.Forms.FlagManipulate.Table0
public import IsaWitness.Forms.IntegerPac.Table0
public import IsaWitness.Forms.LoadStore.Table0
public import IsaWitness.Forms.LoadStore.Table1
public import IsaWitness.Forms.ScalarFP.Table0
public import IsaWitness.Forms.ScalarFP.Table1
public import IsaWitness.Forms.SubtractPointer.Table0
public import IsaWitness.Forms.Sve.Table0
public import IsaWitness.Forms.System.Table0
public import IsaWitness.Forms.VectorArithmetic.Table0
public import IsaWitness.Forms.VectorArithmetic.Table1
public import IsaWitness.Forms.VectorArithmetic.Table2
public import IsaWitness.Forms.VectorPermute.Table0
public import IsaWitness.Forms.VectorTransfer.Table0

set_option autoImplicit false
namespace IsaWitness.Forms.Table.Encode4
open IsaWitness.Std IsaWitness.Forms.Impl IsaWitness.Forms.Kit.Encode

public section
theorem e4_0 : EncValid Forms.VectorArithmetic.SqnegVector.data := by enc_valid
theorem e4_1 : EncValid Forms.VectorArithmetic.SqaddScalar.data := by enc_valid
theorem e4_2 : EncValid Forms.VectorArithmetic.SqaddVector.data := by enc_valid
theorem e4_3 : EncValid Forms.VectorArithmetic.UqaddScalar.data := by enc_valid
theorem e4_4 : EncValid Forms.VectorArithmetic.UqaddVector.data := by enc_valid
theorem e4_5 : EncValid Forms.VectorArithmetic.SqdmlalIndexedScalar.data := by enc_valid
theorem e4_6 : EncValid Forms.VectorArithmetic.SqdmlalIndexedVector.data := by enc_valid
theorem e4_7 : EncValid Forms.VectorArithmetic.SqdmlslIndexedScalar.data := by enc_valid
theorem e4_8 : EncValid Forms.VectorArithmetic.SqdmlslIndexedVector.data := by enc_valid
theorem e4_9 : EncValid Forms.VectorArithmetic.SqdmlalScalar.data := by enc_valid
theorem e4_10 : EncValid Forms.VectorArithmetic.SqdmlalVector.data := by enc_valid
theorem e4_11 : EncValid Forms.VectorArithmetic.SqdmlslScalar.data := by enc_valid
theorem e4_12 : EncValid Forms.VectorArithmetic.SqdmlslVector.data := by enc_valid
theorem e4_13 : EncValid Forms.VectorArithmetic.SqdmulhScalar.data := by enc_valid
theorem e4_14 : EncValid Forms.VectorArithmetic.SqdmulhVector.data := by enc_valid
theorem e4_15 : EncValid Forms.VectorArithmetic.SqrdmulhScalar.data := by enc_valid
theorem e4_16 : EncValid Forms.VectorArithmetic.SqrdmulhVector.data := by enc_valid
theorem e4_17 : EncValid Forms.VectorArithmetic.SqdmulhElementScalar.data := by enc_valid
theorem e4_18 : EncValid Forms.VectorArithmetic.SqdmulhElementVector.data := by enc_valid
theorem e4_19 : EncValid Forms.VectorArithmetic.SqrdmulhElementScalar.data := by enc_valid
theorem e4_20 : EncValid Forms.VectorArithmetic.SqrdmulhElementVector.data := by enc_valid
theorem e4_21 : EncValid Forms.VectorArithmetic.SqdmullScalar.data := by enc_valid
theorem e4_22 : EncValid Forms.VectorArithmetic.SqdmullVector.data := by enc_valid
theorem e4_23 : EncValid Forms.VectorArithmetic.SqdmullIndexedScalar.data := by enc_valid
theorem e4_24 : EncValid Forms.VectorArithmetic.SqdmullIndexedVector.data := by enc_valid
theorem e4_25 : EncValid Forms.VectorArithmetic.SqrdmlahScalar.data := by enc_valid
theorem e4_26 : EncValid Forms.VectorArithmetic.SqrdmlahVector.data := by enc_valid
theorem e4_27 : EncValid Forms.VectorArithmetic.SqrdmlshScalar.data := by enc_valid
theorem e4_28 : EncValid Forms.VectorArithmetic.SqrdmlshVector.data := by enc_valid
theorem e4_29 : EncValid Forms.VectorArithmetic.SqrdmlahElementScalar.data := by enc_valid
theorem e4_30 : EncValid Forms.VectorArithmetic.SqrdmlahElementVector.data := by enc_valid
theorem e4_31 : EncValid Forms.VectorArithmetic.SqrdmlshElementScalar.data := by enc_valid
theorem e4_32 : EncValid Forms.VectorArithmetic.SqrdmlshElementVector.data := by enc_valid
theorem e4_33 : EncValid Forms.VectorArithmetic.SqrshlScalar.data := by enc_valid
theorem e4_34 : EncValid Forms.VectorArithmetic.SqrshlVector.data := by enc_valid
theorem e4_35 : EncValid Forms.VectorArithmetic.SqshlScalar.data := by enc_valid
theorem e4_36 : EncValid Forms.VectorArithmetic.SqshlVector.data := by enc_valid
theorem e4_37 : EncValid Forms.VectorArithmetic.SrshlScalar.data := by enc_valid
theorem e4_38 : EncValid Forms.VectorArithmetic.SrshlVector.data := by enc_valid
theorem e4_39 : EncValid Forms.VectorArithmetic.SshlScalar.data := by enc_valid
theorem e4_40 : EncValid Forms.VectorArithmetic.SshlVector.data := by enc_valid
theorem e4_41 : EncValid Forms.VectorArithmetic.UqrshlScalar.data := by enc_valid
theorem e4_42 : EncValid Forms.VectorArithmetic.UqrshlVector.data := by enc_valid
theorem e4_43 : EncValid Forms.VectorArithmetic.UqshlScalar.data := by enc_valid
theorem e4_44 : EncValid Forms.VectorArithmetic.UqshlVector.data := by enc_valid
theorem e4_45 : EncValid Forms.VectorArithmetic.UrshlScalar.data := by enc_valid
theorem e4_46 : EncValid Forms.VectorArithmetic.UrshlVector.data := by enc_valid
theorem e4_47 : EncValid Forms.VectorArithmetic.UshlScalar.data := by enc_valid
theorem e4_48 : EncValid Forms.VectorArithmetic.Ushl.data := by enc_valid
theorem e4_49 : EncValid Forms.VectorArithmetic.SqrshrnScalar.data := by enc_valid
theorem e4_50 : EncValid Forms.VectorArithmetic.SqrshrnVector.data := by enc_valid
theorem e4_51 : EncValid Forms.VectorArithmetic.SqshrnScalar.data := by enc_valid
theorem e4_52 : EncValid Forms.VectorArithmetic.SqshrnVector.data := by enc_valid
theorem e4_53 : EncValid Forms.VectorArithmetic.UqrshrnScalar.data := by enc_valid
theorem e4_54 : EncValid Forms.VectorArithmetic.UqrshrnVector.data := by enc_valid
theorem e4_55 : EncValid Forms.VectorArithmetic.UqshrnScalar.data := by enc_valid
theorem e4_56 : EncValid Forms.VectorArithmetic.UqshrnVector.data := by enc_valid
theorem e4_57 : EncValid Forms.VectorArithmetic.SqrshrunScalar.data := by enc_valid
theorem e4_58 : EncValid Forms.VectorArithmetic.SqrshrunVector.data := by enc_valid
theorem e4_59 : EncValid Forms.VectorArithmetic.SqshrunScalar.data := by enc_valid
theorem e4_60 : EncValid Forms.VectorArithmetic.SqshrunVector.data := by enc_valid
theorem e4_61 : EncValid Forms.VectorArithmetic.SqshlImmediateScalar.data := by enc_valid
theorem e4_62 : EncValid Forms.VectorArithmetic.SqshlImmediateVector.data := by enc_valid
theorem e4_63 : EncValid Forms.VectorArithmetic.SqshluImmediateScalar.data := by enc_valid
theorem e4_64 : EncValid Forms.VectorArithmetic.SqshluImmediateVector.data := by enc_valid
theorem e4_65 : EncValid Forms.VectorArithmetic.UqshlImmediateScalar.data := by enc_valid
theorem e4_66 : EncValid Forms.VectorArithmetic.UqshlImmediateVector.data := by enc_valid
theorem e4_67 : EncValid Forms.VectorArithmetic.SqsubScalar.data := by enc_valid
theorem e4_68 : EncValid Forms.VectorArithmetic.SqsubVector.data := by enc_valid
theorem e4_69 : EncValid Forms.VectorArithmetic.UqsubScalar.data := by enc_valid
theorem e4_70 : EncValid Forms.VectorArithmetic.UqsubVector.data := by enc_valid
theorem e4_71 : EncValid Forms.VectorArithmetic.SqxtnScalar.data := by enc_valid
theorem e4_72 : EncValid Forms.VectorArithmetic.SqxtnVector.data := by enc_valid
theorem e4_73 : EncValid Forms.VectorArithmetic.UqxtnScalar.data := by enc_valid
theorem e4_74 : EncValid Forms.VectorArithmetic.UqxtnVector.data := by enc_valid
theorem e4_75 : EncValid Forms.VectorArithmetic.SqxtunScalar.data := by enc_valid
theorem e4_76 : EncValid Forms.VectorArithmetic.SqxtunVector.data := by enc_valid
theorem e4_77 : EncValid Forms.VectorArithmetic.SrhaddVector.data := by enc_valid
theorem e4_78 : EncValid Forms.VectorArithmetic.UrhaddVector.data := by enc_valid
theorem e4_79 : EncValid Forms.VectorArithmetic.SriScalar.data := by enc_valid
theorem e4_80 : EncValid Forms.VectorArithmetic.SriVector.data := by enc_valid
theorem e4_81 : EncValid Forms.VectorArithmetic.SrshrScalar.data := by enc_valid
theorem e4_82 : EncValid Forms.VectorArithmetic.SrshrVector.data := by enc_valid
theorem e4_83 : EncValid Forms.VectorArithmetic.SrsraScalar.data := by enc_valid
theorem e4_84 : EncValid Forms.VectorArithmetic.SrsraVector.data := by enc_valid
theorem e4_85 : EncValid Forms.VectorArithmetic.SshrScalar.data := by enc_valid
theorem e4_86 : EncValid Forms.VectorArithmetic.SshrVector.data := by enc_valid
theorem e4_87 : EncValid Forms.VectorArithmetic.SsraScalar.data := by enc_valid
theorem e4_88 : EncValid Forms.VectorArithmetic.SsraVector.data := by enc_valid
theorem e4_89 : EncValid Forms.VectorArithmetic.UrshrScalar.data := by enc_valid
theorem e4_90 : EncValid Forms.VectorArithmetic.UrshrVector.data := by enc_valid
theorem e4_91 : EncValid Forms.VectorArithmetic.UrsraScalar.data := by enc_valid
theorem e4_92 : EncValid Forms.VectorArithmetic.UrsraVector.data := by enc_valid
theorem e4_93 : EncValid Forms.VectorArithmetic.UshrScalar.data := by enc_valid
theorem e4_94 : EncValid Forms.VectorArithmetic.UshrVector.data := by enc_valid
theorem e4_95 : EncValid Forms.VectorArithmetic.UsraScalar.data := by enc_valid
theorem e4_96 : EncValid Forms.VectorArithmetic.UsraVector.data := by enc_valid
theorem e4_97 : EncValid Forms.VectorArithmetic.Sshll.data := by enc_valid
theorem e4_98 : EncValid Forms.VectorArithmetic.Ushll.data := by enc_valid
theorem e4_99 : EncValid Forms.LoadStore.St64b.data := by enc_valid
theorem e4_100 : EncValid Forms.LoadStore.St64bv.data := by enc_valid
theorem e4_101 : EncValid Forms.LoadStore.St64bv0.data := by enc_valid
theorem e4_102 : EncValid Forms.SubtractPointer.Subp.data := by enc_valid
theorem e4_103 : EncValid Forms.SubtractPointer.Subps.data := by enc_valid
theorem e4_104 : EncValid Forms.VectorArithmetic.SudotElement.data := by enc_valid
theorem e4_105 : EncValid Forms.VectorArithmetic.UsdotElement.data := by enc_valid
theorem e4_106 : EncValid Forms.VectorArithmetic.SuqaddScalar.data := by enc_valid
theorem e4_107 : EncValid Forms.VectorArithmetic.SuqaddVector.data := by enc_valid
theorem e4_108 : EncValid Forms.VectorArithmetic.UsqaddScalar.data := by enc_valid
theorem e4_109 : EncValid Forms.VectorArithmetic.UsqaddVector.data := by enc_valid
theorem e4_110 : EncValid Forms.System.Svc.data := by enc_valid
theorem e4_111 : EncValid Forms.LoadStore.Atomic.SWP.data := by enc_valid
theorem e4_112 : EncValid Forms.LoadStore.Atomic.SWPB.data := by enc_valid
theorem e4_113 : EncValid Forms.LoadStore.Atomic.SWPH.data := by enc_valid
theorem e4_114 : EncValid Forms.LoadStore.Atomic.SWPP.data := by enc_valid
theorem e4_115 : EncValid Forms.VectorTransfer.Tbl.data := by enc_valid
theorem e4_116 : EncValid Forms.VectorTransfer.Tbx.data := by enc_valid
theorem e4_117 : EncValid Forms.Branch.TBNZ.data := by enc_valid
theorem e4_118 : EncValid Forms.Branch.TBZ.data := by enc_valid
theorem e4_119 : EncValid Forms.VectorPermute.Trn1.data := by enc_valid
theorem e4_120 : EncValid Forms.VectorPermute.Trn2.data := by enc_valid
theorem e4_121 : EncValid Forms.System.Udf.data := by enc_valid
theorem e4_122 : EncValid Forms.Cssc.Umax.data := by enc_valid
theorem e4_123 : EncValid Forms.Cssc.Umin.data := by enc_valid
theorem e4_124 : EncValid Forms.VectorTransfer.Umov.data := by enc_valid
theorem e4_125 : EncValid Forms.VectorArithmetic.Urecpe.data := by enc_valid
theorem e4_126 : EncValid Forms.VectorArithmetic.Ursqrte.data := by enc_valid
theorem e4_127 : EncValid Forms.VectorPermute.Uzp1.data := by enc_valid
theorem e4_128 : EncValid Forms.VectorPermute.Uzp2.data := by enc_valid
theorem e4_129 : EncValid Forms.FlagManipulate.Xaflag.data := by enc_valid
theorem e4_130 : EncValid Forms.Crypto.XAR.data := by enc_valid
theorem e4_131 : EncValid Forms.IntegerPac.Xpac.data := by enc_valid
theorem e4_132 : EncValid Forms.System.XpacHint.data := by enc_valid
theorem e4_133 : EncValid Forms.VectorArithmetic.Xtn.data := by enc_valid
theorem e4_134 : EncValid Forms.VectorPermute.Zip1.data := by enc_valid
theorem e4_135 : EncValid Forms.VectorPermute.Zip2.data := by enc_valid
theorem e4_136 : EncValid Forms.VectorArithmetic.Smmla.data := by enc_valid
theorem e4_137 : EncValid Forms.VectorArithmetic.Ummla.data := by enc_valid
theorem e4_138 : EncValid Forms.VectorArithmetic.Usmmla.data := by enc_valid
theorem e4_139 : EncValid Forms.VectorArithmetic.UsdotVector.data := by enc_valid
theorem e4_140 : EncValid Forms.Sve.Cntd.data := by enc_valid
theorem e4_141 : EncValid Forms.ScalarFP.Fadd.data := by enc_valid
theorem e4_142 : EncValid Forms.ScalarFP.Fdiv.data := by enc_valid
theorem e4_143 : EncValid Forms.ScalarFP.Fmadd.data := by enc_valid
theorem e4_144 : EncValid Forms.ScalarFP.MinMax.Fmax.data := by enc_valid
theorem e4_145 : EncValid Forms.ScalarFP.MinMax.Fmaxnm.data := by enc_valid
theorem e4_146 : EncValid Forms.ScalarFP.MinMax.Fmin.data := by enc_valid
theorem e4_147 : EncValid Forms.ScalarFP.MinMax.Fminnm.data := by enc_valid
theorem e4_148 : EncValid Forms.ScalarFP.NegatedArithmetic.Fmsub.data := by enc_valid
theorem e4_149 : EncValid Forms.ScalarFP.Fmul.data := by enc_valid
theorem e4_150 : EncValid Forms.ScalarFP.NegatedArithmetic.Fnmadd.data := by enc_valid
theorem e4_151 : EncValid Forms.ScalarFP.NegatedArithmetic.Fnmsub.data := by enc_valid
theorem e4_152 : EncValid Forms.ScalarFP.NegatedArithmetic.Fnmul.data := by enc_valid
theorem e4_153 : EncValid Forms.ScalarFP.Fsub.data := by enc_valid

end
end IsaWitness.Forms.Table.Encode4
