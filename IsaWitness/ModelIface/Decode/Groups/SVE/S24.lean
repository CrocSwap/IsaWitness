/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.SimdRouting

@[expose] public section

/-! Scratch probe: SVE segment 24 as a route table (D776). -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode.SimdRouting
set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.Groups.SVE.S24

def routes : List Route :=
  [
    ⟨.both (.slice 20 12 2642#12) (.slice 13 3 1#3), 2019⟩,
    ⟨.both (.slice 20 12 2650#12) (.slice 13 3 1#3), 2020⟩,
    ⟨.both (.slice 23 9 392#9) (.both (.slice 21 1 0#1) (.slice 13 3 2#3)), 2021⟩,
    ⟨.both (.slice 23 9 392#9) (.both (.slice 21 1 0#1) (.slice 13 3 0#3)), 2022⟩,
    ⟨.both (.slice 23 9 392#9) (.both (.slice 21 1 0#1) (.slice 13 3 3#3)), 2023⟩,
    ⟨.both (.slice 23 9 392#9) (.both (.slice 21 1 0#1) (.slice 13 3 1#3)), 2024⟩,
    ⟨.both (.slice 23 9 393#9) (.both (.slice 21 1 0#1) (.slice 13 3 2#3)), 2025⟩,
    ⟨.both (.slice 23 9 393#9) (.both (.slice 21 1 0#1) (.slice 13 3 0#3)), 2026⟩,
    ⟨.both (.slice 23 9 393#9) (.both (.slice 21 1 0#1) (.slice 13 3 3#3)), 2027⟩,
    ⟨.both (.slice 23 9 393#9) (.both (.slice 21 1 0#1) (.slice 13 3 1#3)), 2028⟩,
    ⟨.both (.slice 23 9 394#9) (.both (.slice 21 1 0#1) (.slice 13 3 2#3)), 2029⟩,
    ⟨.both (.slice 23 9 394#9) (.both (.slice 21 1 0#1) (.slice 13 3 0#3)), 2030⟩,
    ⟨.both (.slice 23 9 394#9) (.both (.slice 21 1 0#1) (.slice 13 3 3#3)), 2031⟩,
    ⟨.both (.slice 23 9 394#9) (.both (.slice 21 1 0#1) (.slice 13 3 1#3)), 2032⟩,
    ⟨.both (.slice 23 9 395#9) (.both (.slice 21 1 0#1) (.slice 13 3 2#3)), 2033⟩,
    ⟨.both (.slice 23 9 395#9) (.both (.slice 21 1 0#1) (.slice 13 3 3#3)), 2034⟩,
    ⟨.both (.slice 23 9 392#9) (.both (.slice 21 1 1#1) (.both (.slice 13 3 0#3) (.slice 4 1
        0#1))), 2035⟩,
    ⟨.both (.slice 23 9 392#9) (.both (.slice 21 1 1#1) (.both (.slice 13 3 1#3) (.slice 4 1
        0#1))), 2036⟩,
    ⟨.both (.slice 23 9 392#9) (.both (.slice 21 1 1#1) (.both (.slice 13 3 2#3) (.slice 4 1
        0#1))), 2037⟩,
    ⟨.both (.slice 23 9 392#9) (.both (.slice 21 1 1#1) (.both (.slice 13 3 3#3) (.slice 4 1
        0#1))), 2038⟩,
    ⟨.both (.slice 23 9 393#9) (.both (.slice 21 1 1#1) (.slice 13 3 2#3)), 2039⟩,
    ⟨.both (.slice 23 9 393#9) (.both (.slice 21 1 1#1) (.slice 13 3 0#3)), 2040⟩,
    ⟨.both (.slice 23 9 393#9) (.both (.slice 21 1 1#1) (.slice 13 3 3#3)), 2041⟩,
    ⟨.both (.slice 23 9 393#9) (.both (.slice 21 1 1#1) (.slice 13 3 1#3)), 2042⟩,
    ⟨.both (.slice 23 9 394#9) (.both (.slice 21 1 1#1) (.slice 13 3 2#3)), 2043⟩,
    ⟨.both (.slice 23 9 394#9) (.both (.slice 21 1 1#1) (.slice 13 3 0#3)), 2044⟩,
    ⟨.both (.slice 23 9 394#9) (.both (.slice 21 1 1#1) (.slice 13 3 3#3)), 2045⟩,
    ⟨.both (.slice 23 9 394#9) (.both (.slice 21 1 1#1) (.slice 13 3 1#3)), 2046⟩,
    ⟨.both (.slice 23 9 395#9) (.both (.slice 21 1 1#1) (.slice 13 3 2#3)), 2047⟩,
    ⟨.both (.slice 23 9 395#9) (.both (.slice 21 1 1#1) (.slice 13 3 3#3)), 2048⟩,
    ⟨.both (.slice 21 11 1568#11) (.both (.slice 13 3 7#3) (.slice 4 1 0#1)), 2049⟩,
    ⟨.both (.slice 21 11 1572#11) (.both (.slice 13 3 7#3) (.slice 4 1 0#1)), 2050⟩,
    ⟨.both (.slice 21 11 1576#11) (.both (.slice 13 3 7#3) (.slice 4 1 0#1)), 2051⟩
  ]

noncomputable def actions (pc : Int) (w : BitVec 32) : List (SailM Unit) :=
  [
    (decode_LD1ROW_Z_P_BI_U32 (fld w 23 2) (fld w 21 2) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w
        0 5)),
    (decode_LD1ROD_Z_P_BI_U64 (fld w 23 2) (fld w 21 2) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w
        0 5)),
    (decode_LD1B_Z_P_BZ_D_x32_unscaled (fld w 23 2) (fld w 22 1) (fld w 16 5) (fld w 14 1) (fld w 13
        1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LD1SB_Z_P_BZ_D_x32_unscaled (fld w 23 2) (fld w 22 1) (fld w 16 5) (fld w 14 1) (fld w
        13 1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LDFF1B_Z_P_BZ_D_x32_unscaled (fld w 23 2) (fld w 22 1) (fld w 16 5) (fld w 14 1) (fld w
        13 1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LDFF1SB_Z_P_BZ_D_x32_unscaled (fld w 23 2) (fld w 22 1) (fld w 16 5) (fld w 14 1) (fld w
        13 1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LD1H_Z_P_BZ_D_x32_unscaled (fld w 23 2) (fld w 22 1) (fld w 16 5) (fld w 14 1) (fld w 13
        1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LD1SH_Z_P_BZ_D_x32_unscaled (fld w 23 2) (fld w 22 1) (fld w 16 5) (fld w 14 1) (fld w
        13 1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LDFF1H_Z_P_BZ_D_x32_unscaled (fld w 23 2) (fld w 22 1) (fld w 16 5) (fld w 14 1) (fld w
        13 1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LDFF1SH_Z_P_BZ_D_x32_unscaled (fld w 23 2) (fld w 22 1) (fld w 16 5) (fld w 14 1) (fld w
        13 1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LD1W_Z_P_BZ_D_x32_unscaled (fld w 23 2) (fld w 22 1) (fld w 16 5) (fld w 14 1) (fld w 13
        1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LD1SW_Z_P_BZ_D_x32_unscaled (fld w 23 2) (fld w 22 1) (fld w 16 5) (fld w 14 1) (fld w
        13 1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LDFF1W_Z_P_BZ_D_x32_unscaled (fld w 23 2) (fld w 22 1) (fld w 16 5) (fld w 14 1) (fld w
        13 1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LDFF1SW_Z_P_BZ_D_x32_unscaled (fld w 23 2) (fld w 22 1) (fld w 16 5) (fld w 14 1) (fld w
        13 1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LD1D_Z_P_BZ_D_x32_unscaled (fld w 23 2) (fld w 22 1) (fld w 16 5) (fld w 14 1) (fld w 13
        1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LDFF1D_Z_P_BZ_D_x32_unscaled (fld w 23 2) (fld w 22 1) (fld w 16 5) (fld w 14 1) (fld w
        13 1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_PRFB_I_P_BZ_D_x32_scaled (fld w 22 1) (fld w 16 5) (fld w 13 2) (fld w 10 3) (fld w 5
        5) (fld w 0 4)),
    (decode_PRFH_I_P_BZ_D_x32_scaled (fld w 22 1) (fld w 16 5) (fld w 13 2) (fld w 10 3) (fld w 5
        5) (fld w 0 4)),
    (decode_PRFW_I_P_BZ_D_x32_scaled (fld w 22 1) (fld w 16 5) (fld w 13 2) (fld w 10 3) (fld w 5
        5) (fld w 0 4)),
    (decode_PRFD_I_P_BZ_D_x32_scaled (fld w 22 1) (fld w 16 5) (fld w 13 2) (fld w 10 3) (fld w 5
        5) (fld w 0 4)),
    (decode_LD1H_Z_P_BZ_D_x32_scaled (fld w 22 1) (fld w 16 5) (fld w 14 1) (fld w 13 1) (fld w 10
        3) (fld w 5 5) (fld w 0 5)),
    (decode_LD1SH_Z_P_BZ_D_x32_scaled (fld w 22 1) (fld w 16 5) (fld w 14 1) (fld w 13 1) (fld w 10
        3) (fld w 5 5) (fld w 0 5)),
    (decode_LDFF1H_Z_P_BZ_D_x32_scaled (fld w 22 1) (fld w 16 5) (fld w 14 1) (fld w 13 1) (fld w 10
        3) (fld w 5 5) (fld w 0 5)),
    (decode_LDFF1SH_Z_P_BZ_D_x32_scaled (fld w 22 1) (fld w 16 5) (fld w 14 1) (fld w 13 1) (fld w
        10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LD1W_Z_P_BZ_D_x32_scaled (fld w 22 1) (fld w 16 5) (fld w 14 1) (fld w 13 1) (fld w 10
        3) (fld w 5 5) (fld w 0 5)),
    (decode_LD1SW_Z_P_BZ_D_x32_scaled (fld w 22 1) (fld w 16 5) (fld w 14 1) (fld w 13 1) (fld w 10
        3) (fld w 5 5) (fld w 0 5)),
    (decode_LDFF1W_Z_P_BZ_D_x32_scaled (fld w 22 1) (fld w 16 5) (fld w 14 1) (fld w 13 1) (fld w 10
        3) (fld w 5 5) (fld w 0 5)),
    (decode_LDFF1SW_Z_P_BZ_D_x32_scaled (fld w 22 1) (fld w 16 5) (fld w 14 1) (fld w 13 1) (fld w
        10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LD1D_Z_P_BZ_D_x32_scaled (fld w 22 1) (fld w 16 5) (fld w 14 1) (fld w 13 1) (fld w 10
        3) (fld w 5 5) (fld w 0 5)),
    (decode_LDFF1D_Z_P_BZ_D_x32_scaled (fld w 22 1) (fld w 16 5) (fld w 14 1) (fld w 13 1) (fld w 10
        3) (fld w 5 5) (fld w 0 5)),
    (decode_PRFB_I_P_AI_D (fld w 23 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 4)),
    (decode_PRFH_I_P_AI_D (fld w 23 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 4)),
    (decode_PRFW_I_P_AI_D (fld w 23 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 4))
  ]

noncomputable def entries (pc : Int) (word : BitVec 32) : List Arm :=
  routes.zipWith (fun r a => ⟨r, a⟩) (actions pc word)

theorem entries_routes (pc : Int) (word : BitVec 32) :
    (entries pc word).map Arm.route = routes := by
  rfl

theorem exactSegment (pc : Int) (word : BitVec 32) :
    __DecodeA64_SVE__seg24 pc word = runSegment word (entries pc word) := by
  unfold __DecodeA64_SVE__seg24 entries routes actions
  simp (config := {decide := true}) only [List.zipWith, runSegment, fld, Guard.test,
    Sail.BitVec.extractLsb, BitVec.extractLsb, Sail.BitVec.castWidth_eq, Nat.reduceSub,
        Nat.reduceAdd,
    singletonSlice, BitVec.extractLsb'_eq_self, Bool.and_assoc, Bool.or_assoc] <;> rfl

end IsaWitness.ModelIface.Decode.Groups.SVE.S24
