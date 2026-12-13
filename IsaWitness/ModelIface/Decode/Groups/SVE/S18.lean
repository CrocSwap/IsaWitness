/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.SimdRouting

@[expose] public section

/-! Scratch probe: SVE segment 18 as a route table (D776). -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode.SimdRouting
set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.Groups.SVE.S18

def routes : List Route :=
  [
    ⟨.slice 10 22 1132792#22, 1770⟩,
    ⟨.both (.slice 21 11 553#11) (.slice 10 6 60#6), 1771⟩,
    ⟨.both (.slice 24 8 4#8) (.both (.slice 21 1 1#1) (.slice 10 6 13#6)), 1772⟩,
    ⟨.both (.slice 21 11 35#11) (.slice 10 6 14#6), 1773⟩,
    ⟨.both (.slice 21 11 33#11) (.slice 10 6 14#6), 1774⟩,
    ⟨.both (.slice 21 11 33#11) (.slice 10 6 15#6), 1775⟩,
    ⟨.both (.slice 21 11 35#11) (.slice 10 6 15#6), 1776⟩,
    ⟨.both (.slice 21 11 37#11) (.slice 10 6 15#6), 1777⟩,
    ⟨.both (.slice 21 11 39#11) (.slice 10 6 15#6), 1778⟩,
    ⟨.both (.slice 23 9 138#9) (.both (.slice 21 1 0#1) (.slice 10 6 52#6)), 1779⟩,
    ⟨.both (.slice 23 9 138#9) (.both (.slice 21 1 0#1) (.slice 10 6 53#6)), 1780⟩,
    ⟨.both (.slice 23 9 139#9) (.both (.slice 21 1 0#1) (.slice 10 6 52#6)), 1781⟩,
    ⟨.both (.slice 23 9 139#9) (.both (.slice 21 1 0#1) (.slice 10 6 53#6)), 1782⟩,
    ⟨.both (.slice 24 8 4#8) (.both (.slice 21 1 1#1) (.slice 10 6 26#6)), 1783⟩,
    ⟨.both (.slice 24 8 4#8) (.both (.slice 21 1 1#1) (.slice 10 6 27#6)), 1784⟩,
    ⟨.both (.slice 24 8 68#8) (.both (.slice 21 1 0#1) (.slice 10 6 48#6)), 1785⟩,
    ⟨.both (.slice 24 8 68#8) (.both (.slice 21 1 0#1) (.slice 10 6 49#6)), 1786⟩,
    ⟨.slice 13 19 10612#19, 1787⟩,
    ⟨.both (.slice 24 8 37#8) (.both (.slice 21 1 1#1) (.both (.slice 14 2 1#2) (.both (.slice 9 1
        0#1) (.slice 4 1 0#1)))), 1788⟩,
    ⟨.both (.slice 24 8 37#8) (.both (.slice 21 1 1#1) (.both (.slice 10 6 23#6) (.both (.slice 4 1
        1#1) (.slice 0 1 0#1)))), 1789⟩,
    ⟨.both (.slice 24 8 37#8) (.both (.slice 21 1 1#1) (.both (.slice 10 6 23#6) (.both (.slice 4 1
        1#1) (.slice 0 1 1#1)))), 1790⟩,
    ⟨.both (.slice 24 8 37#8) (.both (.slice 21 1 1#1) (.both (.slice 10 6 21#6) (.both (.slice 4 1
        1#1) (.slice 0 1 0#1)))), 1791⟩,
    ⟨.both (.slice 24 8 37#8) (.both (.slice 21 1 1#1) (.both (.slice 10 6 21#6) (.both (.slice 4 1
        1#1) (.slice 0 1 1#1)))), 1792⟩,
    ⟨.both (.slice 24 8 37#8) (.both (.slice 21 1 1#1) (.both (.slice 10 6 22#6) (.both (.slice 4 1
        1#1) (.slice 0 1 1#1)))), 1793⟩,
    ⟨.both (.slice 24 8 37#8) (.both (.slice 21 1 1#1) (.both (.slice 10 6 22#6) (.both (.slice 4 1
        1#1) (.slice 0 1 0#1)))), 1794⟩,
    ⟨.both (.slice 24 8 37#8) (.both (.slice 21 1 1#1) (.both (.slice 10 6 20#6) (.both (.slice 4 1
        1#1) (.slice 0 1 1#1)))), 1795⟩,
    ⟨.both (.slice 24 8 37#8) (.both (.slice 21 1 1#1) (.both (.slice 10 6 20#6) (.both (.slice 4 1
        1#1) (.slice 0 1 0#1)))), 1796⟩,
    ⟨.both (.slice 20 12 1115#12) (.both (.slice 10 6 10#6) (.slice 5 1 0#1)), 1797⟩,
    ⟨.both (.slice 20 12 1115#12) (.both (.slice 10 6 2#6) (.slice 5 1 0#1)), 1798⟩,
    ⟨.both (.slice 20 12 1115#12) (.both (.slice 10 6 14#6) (.slice 5 1 0#1)), 1799⟩,
    ⟨.both (.slice 10 22 1133648#22) (.slice 5 1 0#1), 1800⟩,
    ⟨.both (.slice 10 22 1133652#22) (.slice 5 1 0#1), 1801⟩,
    ⟨.both (.slice 10 22 1133650#22) (.slice 5 1 0#1), 1802⟩,
    ⟨.both (.slice 21 11 41#11) (.slice 10 6 9#6), 1803⟩,
    ⟨.both (.slice 20 12 86#12) (.slice 10 6 9#6), 1804⟩,
    ⟨.both (.slice 24 8 68#8) (.both (.slice 21 1 0#1) (.slice 10 6 62#6)), 1805⟩,
    ⟨.both (.slice 24 8 5#8) (.both (.slice 21 1 1#1) (.slice 10 6 13#6)), 1806⟩,
    ⟨.both (.slice 24 8 68#8) (.both (.slice 21 1 0#1) (.slice 10 6 58#6)), 1807⟩,
    ⟨.both (.slice 24 8 68#8) (.both (.slice 21 1 0#1) (.slice 10 6 59#6)), 1808⟩,
    ⟨.both (.slice 24 8 68#8) (.both (.slice 21 1 0#1) (.slice 10 6 56#6)), 1809⟩
  ]

noncomputable def actions (pc : Int) (w : BitVec 32) : List (SailM Unit) :=
  [
    (decode_SM4E_Z_ZZ__ (fld w 22 2) (fld w 5 5) (fld w 0 5)),
    (decode_SM4EKEY_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 5 5) (fld w 0 5)),
    (decode_XAR_Z_ZZI__ (fld w 22 2) (fld w 19 2) (fld w 16 3) (fld w 5 5) (fld w 0 5)),
    (decode_BCAX_Z_ZZZ__ (fld w 16 5) (fld w 5 5) (fld w 0 5)),
    (decode_EOR3_Z_ZZZ__ (fld w 16 5) (fld w 5 5) (fld w 0 5)),
    (decode_BSL_Z_ZZZ__ (fld w 16 5) (fld w 5 5) (fld w 0 5)),
    (decode_BSL1N_Z_ZZZ__ (fld w 16 5) (fld w 5 5) (fld w 0 5)),
    (decode_BSL2N_Z_ZZZ__ (fld w 16 5) (fld w 5 5) (fld w 0 5)),
    (decode_NBSL_Z_ZZZ__ (fld w 16 5) (fld w 5 5) (fld w 0 5)),
    (decode_ADCLB_Z_ZZZ__ (fld w 22 1) (fld w 16 5) (fld w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_ADCLT_Z_ZZZ__ (fld w 22 1) (fld w 16 5) (fld w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_SBCLB_Z_ZZZ__ (fld w 22 1) (fld w 16 5) (fld w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_SBCLT_Z_ZZZ__ (fld w 22 1) (fld w 16 5) (fld w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_SMULH_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_UMULH_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_SCLAMP_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_UCLAMP_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_REVD_Z_P_Z__ (fld w 22 2) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_PSEL_P_PPi__ (fld w 23 1) (fld w 22 1) (fld w 18 3) (fld w 16 2) (fld w 10 4) (fld w 9
        1) (fld w 5 4) (fld w 0 4)),
    (decode_WHILELO_PP_RR__ (fld w 22 2) (fld w 16 5) (fld w 11 1) (fld w 10 1) (fld w 5 5) (fld w 1
        3) (fld w 0 1)),
    (decode_WHILELS_PP_RR__ (fld w 22 2) (fld w 16 5) (fld w 11 1) (fld w 10 1) (fld w 5 5) (fld w 1
        3) (fld w 0 1)),
    (decode_WHILELT_PP_RR__ (fld w 22 2) (fld w 16 5) (fld w 11 1) (fld w 10 1) (fld w 5 5) (fld w 1
        3) (fld w 0 1)),
    (decode_WHILELE_PP_RR__ (fld w 22 2) (fld w 16 5) (fld w 11 1) (fld w 10 1) (fld w 5 5) (fld w 1
        3) (fld w 0 1)),
    (decode_WHILEHI_PP_RR__ (fld w 22 2) (fld w 16 5) (fld w 11 1) (fld w 10 1) (fld w 5 5) (fld w 1
        3) (fld w 0 1)),
    (decode_WHILEHS_PP_RR__ (fld w 22 2) (fld w 16 5) (fld w 11 1) (fld w 10 1) (fld w 5 5) (fld w 1
        3) (fld w 0 1)),
    (decode_WHILEGT_PP_RR__ (fld w 22 2) (fld w 16 5) (fld w 11 1) (fld w 10 1) (fld w 5 5) (fld w 1
        3) (fld w 0 1)),
    (decode_WHILEGE_PP_RR__ (fld w 22 2) (fld w 16 5) (fld w 11 1) (fld w 10 1) (fld w 5 5) (fld w 1
        3) (fld w 0 1)),
    (decode_SQRSHRN_Z_MZ2__ (fld w 22 1) (fld w 20 1) (fld w 16 4) (fld w 12 1) (fld w 11 1) (fld w
        6 4) (fld w 0 5)),
    (decode_SQRSHRUN_Z_MZ2__ (fld w 22 1) (fld w 20 1) (fld w 16 4) (fld w 12 1) (fld w 11 1) (fld w
        6 4) (fld w 0 5)),
    (decode_UQRSHRN_Z_MZ2__ (fld w 22 1) (fld w 20 1) (fld w 16 4) (fld w 12 1) (fld w 11 1) (fld w
        6 4) (fld w 0 5)),
    (decode_SQCVTN_Z_MZ2__ (fld w 22 1) (fld w 19 2) (fld w 11 1) (fld w 6 4) (fld w 0 5)),
    (decode_SQCVTUN_Z_MZ2__ (fld w 22 1) (fld w 19 2) (fld w 6 4) (fld w 0 5)),
    (decode_UQCVTN_Z_MZ2__ (fld w 22 1) (fld w 19 2) (fld w 11 1) (fld w 6 4) (fld w 0 5)),
    (decode_DUPQ_Z_Zi__ (fld w 20 1) (fld w 16 4) (fld w 5 5) (fld w 0 5)),
    (decode_EXTQ_Z_ZI_Des (fld w 16 4) (fld w 5 5) (fld w 0 5)),
    (decode_TBLQ_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 5 5) (fld w 0 5)),
    (decode_TBXQ_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 5 5) (fld w 0 5)),
    (decode_UZPQ1_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_UZPQ2_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_ZIPQ1_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 10 1) (fld w 5 5) (fld w 0 5))
  ]

noncomputable def entries (pc : Int) (word : BitVec 32) : List Arm :=
  routes.zipWith (fun r a => ⟨r, a⟩) (actions pc word)

theorem entries_routes (pc : Int) (word : BitVec 32) :
    (entries pc word).map Arm.route = routes := by
  rfl

theorem exactSegment (pc : Int) (word : BitVec 32) :
    __DecodeA64_SVE__seg18 pc word = runSegment word (entries pc word) := by
  unfold __DecodeA64_SVE__seg18 entries routes actions
  simp (config := {decide := true}) only [List.zipWith, runSegment, fld, Guard.test,
    Sail.BitVec.extractLsb, BitVec.extractLsb, Sail.BitVec.castWidth_eq, Nat.reduceSub,
        Nat.reduceAdd,
    singletonSlice, BitVec.extractLsb'_eq_self, Bool.and_assoc, Bool.or_assoc] <;> rfl

end IsaWitness.ModelIface.Decode.Groups.SVE.S18
