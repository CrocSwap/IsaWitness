/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Kit.Encode
public import IsaWitness.Forms.LoadStore.Table0
public import IsaWitness.Forms.LoadStore.Table1
public import IsaWitness.Forms.SimdFpImmediate.Table0
public import IsaWitness.Forms.SimdFpLiteral.Table0
public import IsaWitness.Forms.SimdFpOrdered.Table0
public import IsaWitness.Forms.SimdFpPair.Table0
public import IsaWitness.Forms.SimdFpRegister.Table0
public import IsaWitness.Forms.SimdFpUnsigned.Table0
public import IsaWitness.Forms.SimdStructure.Table0

set_option autoImplicit false
namespace IsaWitness.Forms.Table.Encode2
open IsaWitness.Std IsaWitness.Forms.Impl IsaWitness.Forms.Kit.Encode

public section
theorem e2_0 : EncValid Forms.SimdStructure.St3MultiplePost.data := by enc_valid
theorem e2_1 : EncValid Forms.SimdStructure.St4.data := by enc_valid
theorem e2_2 : EncValid Forms.SimdStructure.St4MultiplePost.data := by enc_valid
theorem e2_3 : EncValid Forms.LoadStore.Ld64b.data := by enc_valid
theorem e2_4 : EncValid Forms.LoadStore.Atomic.LDADD.data := by enc_valid
theorem e2_5 : EncValid Forms.LoadStore.Atomic.LDADDB.data := by enc_valid
theorem e2_6 : EncValid Forms.LoadStore.Atomic.LDADDH.data := by enc_valid
theorem e2_7 : EncValid Forms.LoadStore.Atomic.LDCLR.data := by enc_valid
theorem e2_8 : EncValid Forms.LoadStore.Atomic.LDCLRB.data := by enc_valid
theorem e2_9 : EncValid Forms.LoadStore.Atomic.LDCLRH.data := by enc_valid
theorem e2_10 : EncValid Forms.LoadStore.Atomic.LDEOR.data := by enc_valid
theorem e2_11 : EncValid Forms.LoadStore.Atomic.LDEORB.data := by enc_valid
theorem e2_12 : EncValid Forms.LoadStore.Atomic.LDEORH.data := by enc_valid
theorem e2_13 : EncValid Forms.LoadStore.Atomic.LDSET.data := by enc_valid
theorem e2_14 : EncValid Forms.LoadStore.Atomic.LDSETB.data := by enc_valid
theorem e2_15 : EncValid Forms.LoadStore.Atomic.LDSETH.data := by enc_valid
theorem e2_16 : EncValid Forms.LoadStore.Atomic.LDSMAX.data := by enc_valid
theorem e2_17 : EncValid Forms.LoadStore.Atomic.LDSMAXB.data := by enc_valid
theorem e2_18 : EncValid Forms.LoadStore.Atomic.LDSMAXH.data := by enc_valid
theorem e2_19 : EncValid Forms.LoadStore.Atomic.LDSMIN.data := by enc_valid
theorem e2_20 : EncValid Forms.LoadStore.Atomic.LDSMINB.data := by enc_valid
theorem e2_21 : EncValid Forms.LoadStore.Atomic.LDSMINH.data := by enc_valid
theorem e2_22 : EncValid Forms.LoadStore.Atomic.LDUMAX.data := by enc_valid
theorem e2_23 : EncValid Forms.LoadStore.Atomic.LDUMAXB.data := by enc_valid
theorem e2_24 : EncValid Forms.LoadStore.Atomic.LDUMAXH.data := by enc_valid
theorem e2_25 : EncValid Forms.LoadStore.Atomic.LDUMIN.data := by enc_valid
theorem e2_26 : EncValid Forms.LoadStore.Atomic.LDUMINB.data := by enc_valid
theorem e2_27 : EncValid Forms.LoadStore.Atomic.LDUMINH.data := by enc_valid
theorem e2_28 : EncValid Forms.LoadStore.Ordered.LDAPR.data := by enc_valid
theorem e2_29 : EncValid Forms.LoadStore.Ordered.LDAPR_WB.data := by enc_valid
theorem e2_30 : EncValid Forms.LoadStore.Ordered.LDAPRB.data := by enc_valid
theorem e2_31 : EncValid Forms.LoadStore.Ordered.LDAPRH.data := by enc_valid
theorem e2_32 : EncValid Forms.LoadStore.Ordered.LDAPUR.data := by enc_valid
theorem e2_33 : EncValid Forms.LoadStore.Ordered.LDAPURB.data := by enc_valid
theorem e2_34 : EncValid Forms.LoadStore.Ordered.LDAPURH.data := by enc_valid
theorem e2_35 : EncValid Forms.LoadStore.Ordered.LDAPURSB.data := by enc_valid
theorem e2_36 : EncValid Forms.LoadStore.Ordered.LDAPURSH.data := by enc_valid
theorem e2_37 : EncValid Forms.LoadStore.Ordered.LDAPURSW.data := by enc_valid
theorem e2_38 : EncValid Forms.LoadStore.Ordered.STLUR.data := by enc_valid
theorem e2_39 : EncValid Forms.LoadStore.Ordered.STLURB.data := by enc_valid
theorem e2_40 : EncValid Forms.LoadStore.Ordered.STLURH.data := by enc_valid
theorem e2_41 : EncValid Forms.SimdFpOrdered.Ldapur.data := by enc_valid
theorem e2_42 : EncValid Forms.SimdFpOrdered.Stlur.data := by enc_valid
theorem e2_43 : EncValid Forms.LoadStore.Ordered.LDAR.data := by enc_valid
theorem e2_44 : EncValid Forms.LoadStore.Ordered.LDARB.data := by enc_valid
theorem e2_45 : EncValid Forms.LoadStore.Ordered.LDARH.data := by enc_valid
theorem e2_46 : EncValid Forms.LoadStore.Ordered.LDLAR.data := by enc_valid
theorem e2_47 : EncValid Forms.LoadStore.Ordered.LDLARB.data := by enc_valid
theorem e2_48 : EncValid Forms.LoadStore.Ordered.LDLARH.data := by enc_valid
theorem e2_49 : EncValid Forms.LoadStore.Ordered.STLLR.data := by enc_valid
theorem e2_50 : EncValid Forms.LoadStore.Ordered.STLLRB.data := by enc_valid
theorem e2_51 : EncValid Forms.LoadStore.Ordered.STLLRH.data := by enc_valid
theorem e2_52 : EncValid Forms.LoadStore.Ordered.STLR.data := by enc_valid
theorem e2_53 : EncValid Forms.LoadStore.Ordered.STLR_WB.data := by enc_valid
theorem e2_54 : EncValid Forms.LoadStore.Ordered.STLRB.data := by enc_valid
theorem e2_55 : EncValid Forms.LoadStore.Ordered.STLRH.data := by enc_valid
theorem e2_56 : EncValid Forms.LoadStore.Exclusive.LDAXP.data := by enc_valid
theorem e2_57 : EncValid Forms.LoadStore.Exclusive.LDXP.data := by enc_valid
theorem e2_58 : EncValid Forms.LoadStore.Exclusive.STLXP.data := by enc_valid
theorem e2_59 : EncValid Forms.LoadStore.Exclusive.STXP.data := by enc_valid
theorem e2_60 : EncValid Forms.LoadStore.Exclusive.LDAXR.data := by enc_valid
theorem e2_61 : EncValid Forms.LoadStore.Exclusive.LDAXRB.data := by enc_valid
theorem e2_62 : EncValid Forms.LoadStore.Exclusive.LDAXRH.data := by enc_valid
theorem e2_63 : EncValid Forms.LoadStore.Exclusive.LDXR.data := by enc_valid
theorem e2_64 : EncValid Forms.LoadStore.Exclusive.LDXRB.data := by enc_valid
theorem e2_65 : EncValid Forms.LoadStore.Exclusive.LDXRH.data := by enc_valid
theorem e2_66 : EncValid Forms.LoadStore.Exclusive.STLXR.data := by enc_valid
theorem e2_67 : EncValid Forms.LoadStore.Exclusive.STLXRB.data := by enc_valid
theorem e2_68 : EncValid Forms.LoadStore.Exclusive.STLXRH.data := by enc_valid
theorem e2_69 : EncValid Forms.LoadStore.Exclusive.STXR.data := by enc_valid
theorem e2_70 : EncValid Forms.LoadStore.Exclusive.STXRB.data := by enc_valid
theorem e2_71 : EncValid Forms.LoadStore.Exclusive.STXRH.data := by enc_valid
theorem e2_72 : EncValid Forms.LoadStore.Atomic.LDCLRP.data := by enc_valid
theorem e2_73 : EncValid Forms.LoadStore.Ldnp.data := by enc_valid
theorem e2_74 : EncValid Forms.LoadStore.Stnp.data := by enc_valid
theorem e2_75 : EncValid Forms.SimdFpPair.Ldnp.data := by enc_valid
theorem e2_76 : EncValid Forms.SimdFpPair.Stnp.data := by enc_valid
theorem e2_77 : EncValid Forms.SimdFpPair.LdpPost.data := by enc_valid
theorem e2_78 : EncValid Forms.SimdFpPair.LdpPre.data := by enc_valid
theorem e2_79 : EncValid Forms.SimdFpPair.LdpOffset.data := by enc_valid
theorem e2_80 : EncValid Forms.SimdFpPair.StpPost.data := by enc_valid
theorem e2_81 : EncValid Forms.SimdFpPair.StpPre.data := by enc_valid
theorem e2_82 : EncValid Forms.SimdFpPair.StpOffset.data := by enc_valid
theorem e2_83 : EncValid Forms.LoadStore.LdpPost.data := by enc_valid
theorem e2_84 : EncValid Forms.LoadStore.LdpPre.data := by enc_valid
theorem e2_85 : EncValid Forms.LoadStore.LdpOffset.data := by enc_valid
theorem e2_86 : EncValid Forms.LoadStore.LdpswPost.data := by enc_valid
theorem e2_87 : EncValid Forms.LoadStore.LdpswPre.data := by enc_valid
theorem e2_88 : EncValid Forms.LoadStore.LdpswOffset.data := by enc_valid
theorem e2_89 : EncValid Forms.LoadStore.StpPost.data := by enc_valid
theorem e2_90 : EncValid Forms.LoadStore.StpPre.data := by enc_valid
theorem e2_91 : EncValid Forms.LoadStore.StpOffset.data := by enc_valid
theorem e2_92 : EncValid Forms.SimdFpImmediate.LdrPost.data := by enc_valid
theorem e2_93 : EncValid Forms.SimdFpImmediate.LdrPre.data := by enc_valid
theorem e2_94 : EncValid Forms.SimdFpUnsigned.Ldr.data := by enc_valid
theorem e2_95 : EncValid Forms.SimdFpImmediate.StrPost.data := by enc_valid
theorem e2_96 : EncValid Forms.SimdFpImmediate.StrPre.data := by enc_valid
theorem e2_97 : EncValid Forms.SimdFpUnsigned.Str.data := by enc_valid
theorem e2_98 : EncValid Forms.LoadStore.LdrLit.data := by enc_valid
theorem e2_99 : EncValid Forms.LoadStore.LdrswLit.data := by enc_valid
theorem e2_100 : EncValid Forms.LoadStore.PrfmLit.data := by enc_valid
theorem e2_101 : EncValid Forms.SimdFpLiteral.data := by enc_valid
theorem e2_102 : EncValid Forms.LoadStore.LdrImmPost.data := by enc_valid
theorem e2_103 : EncValid Forms.LoadStore.LdrImmPre.data := by enc_valid
theorem e2_104 : EncValid Forms.LoadStore.LdrImmU.data := by enc_valid
theorem e2_105 : EncValid Forms.LoadStore.LdrbImmPost.data := by enc_valid
theorem e2_106 : EncValid Forms.LoadStore.LdrbImmPre.data := by enc_valid
theorem e2_107 : EncValid Forms.LoadStore.LdrbImmU.data := by enc_valid
theorem e2_108 : EncValid Forms.LoadStore.LdrhImmPost.data := by enc_valid
theorem e2_109 : EncValid Forms.LoadStore.LdrhImmPre.data := by enc_valid
theorem e2_110 : EncValid Forms.LoadStore.LdrhImmU.data := by enc_valid
theorem e2_111 : EncValid Forms.LoadStore.LdrsbImmPost.data := by enc_valid
theorem e2_112 : EncValid Forms.LoadStore.LdrsbImmPre.data := by enc_valid
theorem e2_113 : EncValid Forms.LoadStore.LdrsbImmU.data := by enc_valid
theorem e2_114 : EncValid Forms.LoadStore.LdrshImmPost.data := by enc_valid
theorem e2_115 : EncValid Forms.LoadStore.LdrshImmPre.data := by enc_valid
theorem e2_116 : EncValid Forms.LoadStore.LdrshImmU.data := by enc_valid
theorem e2_117 : EncValid Forms.LoadStore.LdrswImmPost.data := by enc_valid
theorem e2_118 : EncValid Forms.LoadStore.LdrswImmPre.data := by enc_valid
theorem e2_119 : EncValid Forms.LoadStore.LdrswImmU.data := by enc_valid
theorem e2_120 : EncValid Forms.LoadStore.StrImmPost.data := by enc_valid
theorem e2_121 : EncValid Forms.LoadStore.StrImmPre.data := by enc_valid
theorem e2_122 : EncValid Forms.LoadStore.StrImmU.data := by enc_valid
theorem e2_123 : EncValid Forms.LoadStore.StrbImmPost.data := by enc_valid
theorem e2_124 : EncValid Forms.LoadStore.StrbImmPre.data := by enc_valid
theorem e2_125 : EncValid Forms.LoadStore.StrbImmU.data := by enc_valid
theorem e2_126 : EncValid Forms.LoadStore.StrhImmPost.data := by enc_valid
theorem e2_127 : EncValid Forms.LoadStore.StrhImmPre.data := by enc_valid
theorem e2_128 : EncValid Forms.LoadStore.StrhImmU.data := by enc_valid
theorem e2_129 : EncValid Forms.LoadStore.LdrReg.data := by enc_valid
theorem e2_130 : EncValid Forms.LoadStore.LdrbReg.data := by enc_valid
theorem e2_131 : EncValid Forms.LoadStore.LdrhReg.data := by enc_valid
theorem e2_132 : EncValid Forms.LoadStore.LdrsbReg.data := by enc_valid
theorem e2_133 : EncValid Forms.LoadStore.LdrshReg.data := by enc_valid
theorem e2_134 : EncValid Forms.LoadStore.LdrswReg.data := by enc_valid
theorem e2_135 : EncValid Forms.LoadStore.PrfmReg.data := ⟨by enc_mask, by enc_inj, by
  enc_onto
  intro h3
  apply hres (0xFFE04C18#32, 0xF8A04818#32) (List.Mem.head _)
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases h : i = 3 ∨ i = 4
  · rcases h with rfl | rfl
    · have := congrArg (·.getLsbD 0) h3; simpa [BitVec.getLsbD_extractLsb'] using this
    · have := congrArg (·.getLsbD 1) h3; simpa [BitVec.getLsbD_extractLsb'] using this
  · have hi' : (0xFFE04C18#32 : BitVec 32).getLsbD i =
          Forms.LoadStore.PrfmReg.form.mask.getLsbD i ∧
        (0xF8A04818#32 : BitVec 32).getLsbD i =
          Forms.LoadStore.PrfmReg.form.value.getLsbD i := by
      clear hw hres Rm optHi optLo S Rn rtHi rtLo allowed h3 w
      revert i hi h; decide
    have := congrArg (·.getLsbD i) hw
    simpa [BitVec.getLsbD_and, hi'.1, hi'.2] using this⟩
theorem e2_136 : EncValid Forms.LoadStore.StrReg.data := by enc_valid
theorem e2_137 : EncValid Forms.LoadStore.StrbReg.data := by enc_valid
theorem e2_138 : EncValid Forms.LoadStore.StrhReg.data := by enc_valid
theorem e2_139 : EncValid Forms.SimdFpRegister.Ldr.data := by enc_valid
theorem e2_140 : EncValid Forms.SimdFpRegister.Str.data := by enc_valid
theorem e2_141 : EncValid Forms.LoadStore.Ldra.data := by enc_valid
theorem e2_142 : EncValid Forms.LoadStore.Atomic.LDSETP.data := by enc_valid
theorem e2_143 : EncValid Forms.LoadStore.Ldtr.data := by enc_valid
theorem e2_144 : EncValid Forms.LoadStore.Ldtrb.data := by enc_valid
theorem e2_145 : EncValid Forms.LoadStore.Ldtrh.data := by enc_valid
theorem e2_146 : EncValid Forms.LoadStore.Ldtrsb.data := by enc_valid
theorem e2_147 : EncValid Forms.LoadStore.Ldtrsh.data := by enc_valid
theorem e2_148 : EncValid Forms.LoadStore.Ldtrsw.data := by enc_valid
theorem e2_149 : EncValid Forms.LoadStore.Sttr.data := by enc_valid
theorem e2_150 : EncValid Forms.LoadStore.Sttrb.data := by enc_valid
theorem e2_151 : EncValid Forms.LoadStore.Sttrh.data := by enc_valid
theorem e2_152 : EncValid Forms.SimdFpImmediate.Ldur.data := by enc_valid
theorem e2_153 : EncValid Forms.SimdFpImmediate.Stur.data := by enc_valid
theorem e2_154 : EncValid Forms.LoadStore.Ldur.data := by enc_valid

end
end IsaWitness.Forms.Table.Encode2
