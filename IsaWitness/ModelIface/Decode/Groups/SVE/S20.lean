/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.SimdRouting

@[expose] public section

/-! Scratch probe: SVE segment 20 as a route table (D776). -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode.SimdRouting
set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.Groups.SVE.S20

def routes : List Route :=
  [
    ⟨.both (.slice 23 9 266#9) (.both (.slice 21 1 0#1) (.slice 13 3 3#3)), 1848⟩,
    ⟨.both (.slice 23 9 264#9) (.both (.slice 21 1 1#1) (.both (.slice 13 3 0#3) (.slice 4 1
        0#1))), 1849⟩,
    ⟨.both (.slice 23 9 264#9) (.both (.slice 21 1 1#1) (.both (.slice 13 3 1#3) (.slice 4 1
        0#1))), 1850⟩,
    ⟨.both (.slice 23 9 264#9) (.both (.slice 21 1 1#1) (.both (.slice 13 3 2#3) (.slice 4 1
        0#1))), 1851⟩,
    ⟨.both (.slice 23 9 264#9) (.both (.slice 21 1 1#1) (.both (.slice 13 3 3#3) (.slice 4 1
        0#1))), 1852⟩,
    ⟨.both (.slice 23 9 265#9) (.both (.slice 21 1 1#1) (.slice 13 3 2#3)), 1853⟩,
    ⟨.both (.slice 23 9 265#9) (.both (.slice 21 1 1#1) (.slice 13 3 0#3)), 1854⟩,
    ⟨.both (.slice 23 9 265#9) (.both (.slice 21 1 1#1) (.slice 13 3 3#3)), 1855⟩,
    ⟨.both (.slice 23 9 265#9) (.both (.slice 21 1 1#1) (.slice 13 3 1#3)), 1856⟩,
    ⟨.both (.slice 23 9 266#9) (.both (.slice 21 1 1#1) (.slice 13 3 2#3)), 1857⟩,
    ⟨.both (.slice 23 9 266#9) (.both (.slice 21 1 1#1) (.slice 13 3 3#3)), 1858⟩,
    ⟨.both (.slice 22 10 534#10) (.both (.slice 13 3 0#3) (.slice 4 1 0#1)), 1859⟩,
    ⟨.both (.slice 22 10 534#10) (.slice 13 3 2#3), 1860⟩,
    ⟨.both (.slice 22 10 535#10) (.both (.slice 13 3 0#3) (.slice 4 1 0#1)), 1861⟩,
    ⟨.both (.slice 22 10 535#10) (.both (.slice 13 3 1#3) (.slice 4 1 0#1)), 1862⟩,
    ⟨.both (.slice 22 10 535#10) (.both (.slice 13 3 2#3) (.slice 4 1 0#1)), 1863⟩,
    ⟨.both (.slice 22 10 535#10) (.both (.slice 13 3 3#3) (.slice 4 1 0#1)), 1864⟩,
    ⟨.both (.slice 21 11 1056#11) (.both (.slice 13 3 6#3) (.slice 4 1 0#1)), 1865⟩,
    ⟨.both (.slice 21 11 1060#11) (.both (.slice 13 3 6#3) (.slice 4 1 0#1)), 1866⟩,
    ⟨.both (.slice 21 11 1064#11) (.both (.slice 13 3 6#3) (.slice 4 1 0#1)), 1867⟩,
    ⟨.both (.slice 21 11 1068#11) (.both (.slice 13 3 6#3) (.slice 4 1 0#1)), 1868⟩,
    ⟨.both (.slice 21 11 1056#11) (.both (.slice 13 3 7#3) (.slice 4 1 0#1)), 1869⟩,
    ⟨.both (.slice 21 11 1060#11) (.both (.slice 13 3 7#3) (.slice 4 1 0#1)), 1870⟩,
    ⟨.both (.slice 21 11 1064#11) (.both (.slice 13 3 7#3) (.slice 4 1 0#1)), 1871⟩,
    ⟨.both (.slice 21 11 1068#11) (.both (.slice 13 3 7#3) (.slice 4 1 0#1)), 1872⟩,
    ⟨.both (.slice 21 11 1057#11) (.slice 13 3 6#3), 1873⟩,
    ⟨.both (.slice 21 11 1057#11) (.slice 13 3 4#3), 1874⟩,
    ⟨.both (.slice 21 11 1057#11) (.slice 13 3 7#3), 1875⟩,
    ⟨.both (.slice 21 11 1057#11) (.slice 13 3 5#3), 1876⟩,
    ⟨.both (.slice 21 11 1061#11) (.slice 13 3 6#3), 1877⟩,
    ⟨.both (.slice 21 11 1061#11) (.slice 13 3 4#3), 1878⟩,
    ⟨.both (.slice 21 11 1061#11) (.slice 13 3 7#3), 1879⟩,
    ⟨.both (.slice 21 11 1061#11) (.slice 13 3 5#3), 1880⟩,
    ⟨.both (.slice 21 11 1065#11) (.slice 13 3 6#3), 1881⟩,
    ⟨.both (.slice 21 11 1065#11) (.slice 13 3 7#3), 1882⟩,
    ⟨.both (.slice 22 10 529#10) (.slice 13 3 4#3), 1883⟩,
    ⟨.both (.slice 22 10 529#10) (.slice 13 3 5#3), 1884⟩,
    ⟨.both (.slice 22 10 529#10) (.slice 13 3 6#3), 1885⟩
  ]

noncomputable def actions (pc : Int) (w : BitVec 32) : List (SailM Unit) :=
  [
    (decode_LDFF1W_Z_P_BZ_S_x32_unscaled (fld w 22 1) (fld w 16 5) (fld w 14 1) (fld w 13 1) (fld w
        10 3) (fld w 5 5) (fld w 0 5)),
    (decode_PRFB_I_P_BZ_S_x32_scaled (fld w 22 1) (fld w 16 5) (fld w 13 2) (fld w 10 3) (fld w 5
        5) (fld w 0 4)),
    (decode_PRFH_I_P_BZ_S_x32_scaled (fld w 22 1) (fld w 16 5) (fld w 13 2) (fld w 10 3) (fld w 5
        5) (fld w 0 4)),
    (decode_PRFW_I_P_BZ_S_x32_scaled (fld w 22 1) (fld w 16 5) (fld w 13 2) (fld w 10 3) (fld w 5
        5) (fld w 0 4)),
    (decode_PRFD_I_P_BZ_S_x32_scaled (fld w 22 1) (fld w 16 5) (fld w 13 2) (fld w 10 3) (fld w 5
        5) (fld w 0 4)),
    (decode_LD1H_Z_P_BZ_S_x32_scaled (fld w 22 1) (fld w 16 5) (fld w 14 1) (fld w 13 1) (fld w 10
        3) (fld w 5 5) (fld w 0 5)),
    (decode_LD1SH_Z_P_BZ_S_x32_scaled (fld w 22 1) (fld w 16 5) (fld w 14 1) (fld w 13 1) (fld w 10
        3) (fld w 5 5) (fld w 0 5)),
    (decode_LDFF1H_Z_P_BZ_S_x32_scaled (fld w 22 1) (fld w 16 5) (fld w 14 1) (fld w 13 1) (fld w 10
        3) (fld w 5 5) (fld w 0 5)),
    (decode_LDFF1SH_Z_P_BZ_S_x32_scaled (fld w 22 1) (fld w 16 5) (fld w 14 1) (fld w 13 1) (fld w
        10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LD1W_Z_P_BZ_S_x32_scaled (fld w 22 1) (fld w 16 5) (fld w 14 1) (fld w 13 1) (fld w 10
        3) (fld w 5 5) (fld w 0 5)),
    (decode_LDFF1W_Z_P_BZ_S_x32_scaled (fld w 22 1) (fld w 16 5) (fld w 14 1) (fld w 13 1) (fld w 10
        3) (fld w 5 5) (fld w 0 5)),
    (decode_LDR_P_BI__ (fld w 16 6) (fld w 10 3) (fld w 5 5) (fld w 0 4)),
    (decode_LDR_Z_BI__ (fld w 16 6) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_PRFB_I_P_BI_S (fld w 16 6) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 0 4)),
    (decode_PRFH_I_P_BI_S (fld w 16 6) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 0 4)),
    (decode_PRFW_I_P_BI_S (fld w 16 6) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 0 4)),
    (decode_PRFD_I_P_BI_S (fld w 16 6) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 0 4)),
    (decode_PRFB_I_P_BR_S (fld w 23 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 4)),
    (decode_PRFH_I_P_BR_S (fld w 23 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 4)),
    (decode_PRFW_I_P_BR_S (fld w 23 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 4)),
    (decode_PRFD_I_P_BR_S (fld w 23 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 4)),
    (decode_PRFB_I_P_AI_S (fld w 23 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 4)),
    (decode_PRFH_I_P_AI_S (fld w 23 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 4)),
    (decode_PRFW_I_P_AI_S (fld w 23 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 4)),
    (decode_PRFD_I_P_AI_S (fld w 23 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 4)),
    (decode_LD1B_Z_P_AI_S (fld w 23 2) (fld w 16 5) (fld w 14 1) (fld w 13 1) (fld w 10 3) (fld w 5
        5) (fld w 0 5)),
    (decode_LD1SB_Z_P_AI_S (fld w 23 2) (fld w 16 5) (fld w 14 1) (fld w 13 1) (fld w 10 3) (fld w 5
        5) (fld w 0 5)),
    (decode_LDFF1B_Z_P_AI_S (fld w 23 2) (fld w 16 5) (fld w 14 1) (fld w 13 1) (fld w 10 3) (fld w
        5 5) (fld w 0 5)),
    (decode_LDFF1SB_Z_P_AI_S (fld w 23 2) (fld w 16 5) (fld w 14 1) (fld w 13 1) (fld w 10 3) (fld w
        5 5) (fld w 0 5)),
    (decode_LD1H_Z_P_AI_S (fld w 23 2) (fld w 16 5) (fld w 14 1) (fld w 13 1) (fld w 10 3) (fld w 5
        5) (fld w 0 5)),
    (decode_LD1SH_Z_P_AI_S (fld w 23 2) (fld w 16 5) (fld w 14 1) (fld w 13 1) (fld w 10 3) (fld w 5
        5) (fld w 0 5)),
    (decode_LDFF1H_Z_P_AI_S (fld w 23 2) (fld w 16 5) (fld w 14 1) (fld w 13 1) (fld w 10 3) (fld w
        5 5) (fld w 0 5)),
    (decode_LDFF1SH_Z_P_AI_S (fld w 23 2) (fld w 16 5) (fld w 14 1) (fld w 13 1) (fld w 10 3) (fld w
        5 5) (fld w 0 5)),
    (decode_LD1W_Z_P_AI_S (fld w 23 2) (fld w 16 5) (fld w 14 1) (fld w 13 1) (fld w 10 3) (fld w 5
        5) (fld w 0 5)),
    (decode_LDFF1W_Z_P_AI_S (fld w 23 2) (fld w 16 5) (fld w 14 1) (fld w 13 1) (fld w 10 3) (fld w
        5 5) (fld w 0 5)),
    (decode_LD1RB_Z_P_BI_U8 (fld w 23 2) (fld w 16 6) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 0
        5)),
    (decode_LD1RB_Z_P_BI_U16 (fld w 23 2) (fld w 16 6) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w
        0 5)),
    (decode_LD1RB_Z_P_BI_U32 (fld w 23 2) (fld w 16 6) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w
        0 5))
  ]

noncomputable def entries (pc : Int) (word : BitVec 32) : List Arm :=
  routes.zipWith (fun r a => ⟨r, a⟩) (actions pc word)

theorem entries_routes (pc : Int) (word : BitVec 32) :
    (entries pc word).map Arm.route = routes := by
  rfl

theorem exactSegment (pc : Int) (word : BitVec 32) :
    __DecodeA64_SVE__seg20 pc word = runSegment word (entries pc word) := by
  unfold __DecodeA64_SVE__seg20 entries routes actions
  simp (config := {decide := true}) only [List.zipWith, runSegment, fld, Guard.test,
    Sail.BitVec.extractLsb, BitVec.extractLsb, Sail.BitVec.castWidth_eq, Nat.reduceSub,
        Nat.reduceAdd,
    singletonSlice, BitVec.extractLsb'_eq_self, Bool.and_assoc, Bool.or_assoc] <;> rfl

end IsaWitness.ModelIface.Decode.Groups.SVE.S20
