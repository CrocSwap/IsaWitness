/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.SimdRouting

@[expose] public section

/-! Scratch probe: SVE segment 19 as a route table (D776). -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode.SimdRouting
set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.Groups.SVE.S19

def routes : List Route :=
  [
    ⟨.both (.slice 24 8 68#8) (.both (.slice 21 1 0#1) (.slice 10 6 57#6)), 1810⟩,
    ⟨.both (.slice 24 8 4#8) (.slice 13 9 241#9), 1811⟩,
    ⟨.both (.slice 24 8 4#8) (.slice 13 9 233#9), 1812⟩,
    ⟨.both (.slice 24 8 4#8) (.slice 13 9 225#9), 1813⟩,
    ⟨.both (.slice 24 8 4#8) (.slice 13 9 41#9), 1814⟩,
    ⟨.both (.slice 24 8 4#8) (.slice 13 9 97#9), 1815⟩,
    ⟨.both (.slice 24 8 4#8) (.slice 13 9 105#9), 1816⟩,
    ⟨.both (.slice 24 8 4#8) (.slice 13 9 113#9), 1817⟩,
    ⟨.both (.slice 24 8 4#8) (.slice 13 9 121#9), 1818⟩,
    ⟨.slice 9 23 169372#23, 1819⟩,
    ⟨.both (.slice 18 14 331#14) (.slice 9 8 156#8), 1820⟩,
    ⟨.both (.slice 19 13 173#13) (.slice 9 8 156#8), 1821⟩,
    ⟨.both (.slice 23 9 11#9) (.both (.slice 19 3 5#3) (.slice 9 8 156#8)), 1822⟩,
    ⟨.both (.slice 10 22 84622#22) (.slice 4 1 0#1), 1823⟩,
    ⟨.both (.slice 18 14 331#14) (.both (.slice 10 7 14#7) (.slice 4 1 0#1)), 1824⟩,
    ⟨.both (.slice 19 13 173#13) (.both (.slice 10 7 14#7) (.slice 4 1 0#1)), 1825⟩,
    ⟨.both (.slice 23 9 11#9) (.both (.slice 19 3 5#3) (.both (.slice 10 7 14#7) (.slice 4 1
        0#1))), 1826⟩,
    ⟨.both (.slice 24 8 37#8) (.both (.slice 10 12 2076#12) (.slice 4 1 1#1)), 1827⟩,
    ⟨.both (.slice 24 8 37#8) (.both (.slice 9 13 4154#13) (.slice 4 1 1#1)), 1828⟩,
    ⟨.both (.slice 24 8 37#8) (.slice 3 19 265986#19), 1829⟩,
    ⟨.both (.slice 24 8 37#8) (.both (.slice 11 11 1040#11) (.slice 9 1 1#1)), 1830⟩,
    ⟨.both (.slice 24 8 37#8) (.both (.slice 21 1 1#1) (.both (.slice 14 2 1#2) (.both (.slice 10 3
        3#3) (.slice 3 2 2#2)))), 1831⟩,
    ⟨.both (.slice 24 8 37#8) (.both (.slice 21 1 1#1) (.both (.slice 14 2 1#2) (.both (.slice 10 3
        3#3) (.slice 3 2 3#2)))), 1832⟩,
    ⟨.both (.slice 24 8 37#8) (.both (.slice 21 1 1#1) (.both (.slice 14 2 1#2) (.both (.slice 10 3
        1#3) (.slice 3 2 2#2)))), 1833⟩,
    ⟨.both (.slice 24 8 37#8) (.both (.slice 21 1 1#1) (.both (.slice 14 2 1#2) (.both (.slice 10 3
        1#3) (.slice 3 2 3#2)))), 1834⟩,
    ⟨.both (.slice 24 8 37#8) (.both (.slice 21 1 1#1) (.both (.slice 14 2 1#2) (.both (.slice 10 3
        2#3) (.slice 3 2 3#2)))), 1835⟩,
    ⟨.both (.slice 24 8 37#8) (.both (.slice 21 1 1#1) (.both (.slice 14 2 1#2) (.both (.slice 10 3
        2#3) (.slice 3 2 2#2)))), 1836⟩,
    ⟨.both (.slice 24 8 37#8) (.both (.slice 21 1 1#1) (.both (.slice 14 2 1#2) (.both (.slice 10 3
        0#3) (.slice 3 2 3#2)))), 1837⟩,
    ⟨.both (.slice 24 8 37#8) (.both (.slice 21 1 1#1) (.both (.slice 14 2 1#2) (.both (.slice 10 3
        0#3) (.slice 3 2 2#2)))), 1838⟩,
    ⟨.both (.slice 23 9 264#9) (.both (.slice 21 1 0#1) (.slice 13 3 2#3)), 1839⟩,
    ⟨.both (.slice 23 9 264#9) (.both (.slice 21 1 0#1) (.slice 13 3 0#3)), 1840⟩,
    ⟨.both (.slice 23 9 264#9) (.both (.slice 21 1 0#1) (.slice 13 3 3#3)), 1841⟩,
    ⟨.both (.slice 23 9 264#9) (.both (.slice 21 1 0#1) (.slice 13 3 1#3)), 1842⟩,
    ⟨.both (.slice 23 9 265#9) (.both (.slice 21 1 0#1) (.slice 13 3 2#3)), 1843⟩,
    ⟨.both (.slice 23 9 265#9) (.both (.slice 21 1 0#1) (.slice 13 3 0#3)), 1844⟩,
    ⟨.both (.slice 23 9 265#9) (.both (.slice 21 1 0#1) (.slice 13 3 3#3)), 1845⟩,
    ⟨.both (.slice 23 9 265#9) (.both (.slice 21 1 0#1) (.slice 13 3 1#3)), 1846⟩,
    ⟨.both (.slice 23 9 266#9) (.both (.slice 21 1 0#1) (.slice 13 3 2#3)), 1847⟩
  ]

noncomputable def actions (pc : Int) (w : BitVec 32) : List (SailM Unit) :=
  [
    (decode_ZIPQ2_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_ANDQV_Z_P_Z__ (fld w 22 2) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_EORQV_Z_P_Z__ (fld w 22 2) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_ORQV_Z_P_Z__ (fld w 22 2) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_ADDQV_Z_P_Z__ (fld w 22 2) (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_SMAXQV_Z_P_Z__ (fld w 22 2) (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_UMAXQV_Z_P_Z__ (fld w 22 2) (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_SMINQV_Z_P_Z__ (fld w 22 2) (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_UMINQV_Z_P_Z__ (fld w 22 2) (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_PMOV_Z_PI_B (fld w 5 4) (fld w 0 5)),
    (decode_PMOV_Z_PI_H (fld w 17 1) (fld w 5 4) (fld w 0 5)),
    (decode_PMOV_Z_PI_S (fld w 17 2) (fld w 5 4) (fld w 0 5)),
    (decode_PMOV_Z_PI_D (fld w 22 1) (fld w 17 2) (fld w 5 4) (fld w 0 5)),
    (decode_PMOV_P_ZI_B (fld w 5 5) (fld w 0 4)),
    (decode_PMOV_P_ZI_H (fld w 17 1) (fld w 5 5) (fld w 0 4)),
    (decode_PMOV_P_ZI_S (fld w 17 2) (fld w 5 5) (fld w 0 4)),
    (decode_PMOV_P_ZI_D (fld w 22 1) (fld w 17 2) (fld w 5 5) (fld w 0 4)),
    (decode_PEXT_PN_RR__ (fld w 22 2) (fld w 8 2) (fld w 5 3) (fld w 0 4)),
    (decode_PEXT_PP_RR__ (fld w 22 2) (fld w 8 1) (fld w 5 3) (fld w 0 4)),
    (decode_PTRUE_PN_I__ (fld w 22 2) (fld w 0 3)),
    (decode_CNTP_R_PN__ (fld w 22 2) (fld w 10 1) (fld w 5 4) (fld w 0 5)),
    (decode_WHILELO_PN_RR__ (fld w 22 2) (fld w 16 5) (fld w 13 1) (fld w 11 1) (fld w 10 1) (fld w
        5 5) (fld w 3 1) (fld w 0 3)),
    (decode_WHILELS_PN_RR__ (fld w 22 2) (fld w 16 5) (fld w 13 1) (fld w 11 1) (fld w 10 1) (fld w
        5 5) (fld w 3 1) (fld w 0 3)),
    (decode_WHILELT_PN_RR__ (fld w 22 2) (fld w 16 5) (fld w 13 1) (fld w 11 1) (fld w 10 1) (fld w
        5 5) (fld w 3 1) (fld w 0 3)),
    (decode_WHILELE_PN_RR__ (fld w 22 2) (fld w 16 5) (fld w 13 1) (fld w 11 1) (fld w 10 1) (fld w
        5 5) (fld w 3 1) (fld w 0 3)),
    (decode_WHILEHI_PN_RR__ (fld w 22 2) (fld w 16 5) (fld w 13 1) (fld w 11 1) (fld w 10 1) (fld w
        5 5) (fld w 3 1) (fld w 0 3)),
    (decode_WHILEHS_PN_RR__ (fld w 22 2) (fld w 16 5) (fld w 13 1) (fld w 11 1) (fld w 10 1) (fld w
        5 5) (fld w 3 1) (fld w 0 3)),
    (decode_WHILEGT_PN_RR__ (fld w 22 2) (fld w 16 5) (fld w 13 1) (fld w 11 1) (fld w 10 1) (fld w
        5 5) (fld w 3 1) (fld w 0 3)),
    (decode_WHILEGE_PN_RR__ (fld w 22 2) (fld w 16 5) (fld w 13 1) (fld w 11 1) (fld w 10 1) (fld w
        5 5) (fld w 3 1) (fld w 0 3)),
    (decode_LD1B_Z_P_BZ_S_x32_unscaled (fld w 22 1) (fld w 16 5) (fld w 14 1) (fld w 13 1) (fld w 10
        3) (fld w 5 5) (fld w 0 5)),
    (decode_LD1SB_Z_P_BZ_S_x32_unscaled (fld w 22 1) (fld w 16 5) (fld w 14 1) (fld w 13 1) (fld w
        10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LDFF1B_Z_P_BZ_S_x32_unscaled (fld w 22 1) (fld w 16 5) (fld w 14 1) (fld w 13 1) (fld w
        10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LDFF1SB_Z_P_BZ_S_x32_unscaled (fld w 22 1) (fld w 16 5) (fld w 14 1) (fld w 13 1) (fld w
        10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LD1H_Z_P_BZ_S_x32_unscaled (fld w 22 1) (fld w 16 5) (fld w 14 1) (fld w 13 1) (fld w 10
        3) (fld w 5 5) (fld w 0 5)),
    (decode_LD1SH_Z_P_BZ_S_x32_unscaled (fld w 22 1) (fld w 16 5) (fld w 14 1) (fld w 13 1) (fld w
        10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LDFF1H_Z_P_BZ_S_x32_unscaled (fld w 22 1) (fld w 16 5) (fld w 14 1) (fld w 13 1) (fld w
        10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LDFF1SH_Z_P_BZ_S_x32_unscaled (fld w 22 1) (fld w 16 5) (fld w 14 1) (fld w 13 1) (fld w
        10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LD1W_Z_P_BZ_S_x32_unscaled (fld w 22 1) (fld w 16 5) (fld w 14 1) (fld w 13 1) (fld w 10
        3) (fld w 5 5) (fld w 0 5))
  ]

noncomputable def entries (pc : Int) (word : BitVec 32) : List Arm :=
  routes.zipWith (fun r a => ⟨r, a⟩) (actions pc word)

theorem entries_routes (pc : Int) (word : BitVec 32) :
    (entries pc word).map Arm.route = routes := by
  rfl

theorem exactSegment (pc : Int) (word : BitVec 32) :
    __DecodeA64_SVE__seg19 pc word = runSegment word (entries pc word) := by
  unfold __DecodeA64_SVE__seg19 entries routes actions
  simp (config := {decide := true}) only [List.zipWith, runSegment, fld, Guard.test,
    Sail.BitVec.extractLsb, BitVec.extractLsb, Sail.BitVec.castWidth_eq, Nat.reduceSub,
        Nat.reduceAdd,
    singletonSlice, BitVec.extractLsb'_eq_self, Bool.and_assoc, Bool.or_assoc] <;> rfl

end IsaWitness.ModelIface.Decode.Groups.SVE.S19
