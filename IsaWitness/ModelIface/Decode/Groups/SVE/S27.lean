/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.SimdRouting

@[expose] public section

/-! Scratch probe: SVE segment 27 as a route table (D776). -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode.SimdRouting
set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.Groups.SVE.S27

def routes : List Route :=
  [
    ⟨.both (.slice 21 11 1835#11) (.both (.slice 15 1 1#1) (.slice 13 1 0#1)), 2133⟩,
    ⟨.both (.slice 21 11 1824#11) (.slice 13 3 5#3), 2134⟩,
    ⟨.both (.slice 21 11 1828#11) (.slice 13 3 5#3), 2135⟩,
    ⟨.both (.slice 21 11 1832#11) (.slice 13 3 5#3), 2136⟩,
    ⟨.both (.slice 21 11 1836#11) (.slice 13 3 5#3), 2137⟩,
    ⟨.both (.slice 21 11 1829#11) (.slice 13 3 5#3), 2138⟩,
    ⟨.both (.slice 21 11 1833#11) (.slice 13 3 5#3), 2139⟩,
    ⟨.both (.slice 21 11 1837#11) (.slice 13 3 5#3), 2140⟩,
    ⟨.both (.slice 21 11 1826#11) (.slice 13 3 5#3), 2141⟩,
    ⟨.both (.slice 21 11 1830#11) (.slice 13 3 5#3), 2142⟩,
    ⟨.both (.slice 21 11 1834#11) (.slice 13 3 5#3), 2143⟩,
    ⟨.both (.slice 21 11 1838#11) (.slice 13 3 5#3), 2144⟩,
    ⟨.both (.slice 21 11 1827#11) (.slice 13 3 5#3), 2145⟩,
    ⟨.both (.slice 21 11 1831#11) (.slice 13 3 5#3), 2146⟩,
    ⟨.both (.slice 21 11 1835#11) (.slice 13 3 5#3), 2147⟩,
    ⟨.both (.slice 23 9 456#9) (.both (.slice 20 1 0#1) (.slice 13 3 7#3)), 2148⟩,
    ⟨.both (.slice 23 9 457#9) (.both (.slice 20 1 0#1) (.slice 13 3 7#3)), 2149⟩,
    ⟨.both (.slice 22 10 917#10) (.both (.slice 20 1 0#1) (.slice 13 3 7#3)), 2150⟩,
    ⟨.both (.slice 20 12 3678#12) (.slice 13 3 7#3), 2151⟩,
    ⟨.both (.slice 20 12 3664#12) (.slice 13 3 7#3), 2152⟩,
    ⟨.both (.slice 20 12 3676#12) (.slice 13 3 7#3), 2153⟩,
    ⟨.both (.slice 20 12 3649#12) (.slice 13 3 7#3), 2154⟩,
    ⟨.both (.slice 20 12 3657#12) (.slice 13 3 7#3), 2155⟩,
    ⟨.both (.slice 20 12 3665#12) (.slice 13 3 7#3), 2156⟩,
    ⟨.both (.slice 20 12 3673#12) (.slice 13 3 7#3), 2157⟩,
    ⟨.both (.slice 20 12 3651#12) (.slice 13 3 7#3), 2158⟩,
    ⟨.both (.slice 20 12 3659#12) (.slice 13 3 7#3), 2159⟩,
    ⟨.both (.slice 20 12 3667#12) (.slice 13 3 7#3), 2160⟩,
    ⟨.both (.slice 20 12 3675#12) (.slice 13 3 7#3), 2161⟩,
    ⟨.both (.slice 20 12 3653#12) (.slice 13 3 7#3), 2162⟩,
    ⟨.both (.slice 20 12 3661#12) (.slice 13 3 7#3), 2163⟩,
    ⟨.both (.slice 20 12 3669#12) (.slice 13 3 7#3), 2164⟩,
    ⟨.both (.slice 20 12 3677#12) (.slice 13 3 7#3), 2165⟩,
    ⟨.both (.slice 20 12 3655#12) (.slice 13 3 7#3), 2166⟩,
    ⟨.both (.slice 20 12 3663#12) (.slice 13 3 7#3), 2167⟩,
    ⟨.both (.slice 20 12 3671#12) (.slice 13 3 7#3), 2168⟩,
    ⟨.both (.slice 20 12 3679#12) (.slice 13 3 7#3), 2169⟩,
    ⟨.both (.slice 20 12 3652#12) (.slice 13 3 0#3), 2170⟩,
    ⟨.both (.slice 20 12 3656#12) (.slice 13 3 0#3), 2171⟩,
    ⟨.both (.slice 20 12 3660#12) (.slice 13 3 0#3), 2172⟩,
    ⟨.both (.slice 21 11 1056#11) (.slice 13 3 5#3), 2173⟩,
    ⟨.both (.slice 21 11 1060#11) (.slice 13 3 5#3), 2174⟩,
    ⟨.both (.slice 21 11 1064#11) (.slice 13 3 5#3), 2175⟩,
    ⟨.both (.slice 21 11 1056#11) (.slice 13 3 4#3), 2176⟩
  ]

noncomputable def actions (pc : Int) (w : BitVec 32) : List (SailM Unit) :=
  [
    (decode_ST1W_Z_P_BZ_S_x32_scaled (fld w 23 2) (fld w 16 5) (fld w 14 1) (fld w 10 3) (fld w 5
        5) (fld w 0 5)),
    (decode_ST1B_Z_P_BZ_D_64_unscaled (fld w 23 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0
        5)),
    (decode_ST1H_Z_P_BZ_D_64_unscaled (fld w 23 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0
        5)),
    (decode_ST1W_Z_P_BZ_D_64_unscaled (fld w 23 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0
        5)),
    (decode_ST1D_Z_P_BZ_D_64_unscaled (fld w 23 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0
        5)),
    (decode_ST1H_Z_P_BZ_D_64_scaled (fld w 23 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_ST1W_Z_P_BZ_D_64_scaled (fld w 23 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_ST1D_Z_P_BZ_D_64_scaled (fld w 23 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_ST1B_Z_P_AI_D (fld w 23 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_ST1H_Z_P_AI_D (fld w 23 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_ST1W_Z_P_AI_D (fld w 23 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_ST1D_Z_P_AI_D (fld w 23 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_ST1B_Z_P_AI_S (fld w 23 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_ST1H_Z_P_AI_S (fld w 23 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_ST1W_Z_P_AI_S (fld w 23 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_ST1B_Z_P_BI__ (fld w 23 2) (fld w 21 2) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w 0
        5)),
    (decode_ST1H_Z_P_BI__ (fld w 23 2) (fld w 21 2) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w 0
        5)),
    (decode_ST1W_Z_P_BI__ (fld w 23 2) (fld w 21 1) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w 0
        5)),
    (decode_ST1D_Z_P_BI__ (fld w 23 2) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_ST1W_Z_P_BI_U128 (fld w 23 2) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_ST1D_Z_P_BI_U128 (fld w 23 2) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_STNT1B_Z_P_BI_Contiguous (fld w 23 2) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w 0
        5)),
    (decode_STNT1H_Z_P_BI_Contiguous (fld w 23 2) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w 0
        5)),
    (decode_STNT1W_Z_P_BI_Contiguous (fld w 23 2) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w 0
        5)),
    (decode_STNT1D_Z_P_BI_Contiguous (fld w 23 2) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w 0
        5)),
    (decode_ST2B_Z_P_BI_Contiguous (fld w 23 2) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_ST2H_Z_P_BI_Contiguous (fld w 23 2) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_ST2W_Z_P_BI_Contiguous (fld w 23 2) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_ST2D_Z_P_BI_Contiguous (fld w 23 2) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_ST3B_Z_P_BI_Contiguous (fld w 23 2) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_ST3H_Z_P_BI_Contiguous (fld w 23 2) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_ST3W_Z_P_BI_Contiguous (fld w 23 2) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_ST3D_Z_P_BI_Contiguous (fld w 23 2) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_ST4B_Z_P_BI_Contiguous (fld w 23 2) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_ST4H_Z_P_BI_Contiguous (fld w 23 2) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_ST4W_Z_P_BI_Contiguous (fld w 23 2) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_ST4D_Z_P_BI_Contiguous (fld w 23 2) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_ST2Q_Z_P_BI_Contiguous (fld w 22 2) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_ST3Q_Z_P_BI_Contiguous (fld w 22 2) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_ST4Q_Z_P_BI_Contiguous (fld w 22 2) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LDNT1B_Z_P_AR_S_x32_unscaled (fld w 23 2) (fld w 16 5) (fld w 13 1) (fld w 10 3) (fld w
        5 5) (fld w 0 5)),
    (decode_LDNT1H_Z_P_AR_S_x32_unscaled (fld w 23 2) (fld w 16 5) (fld w 13 1) (fld w 10 3) (fld w
        5 5) (fld w 0 5)),
    (decode_LDNT1W_Z_P_AR_S_x32_unscaled (fld w 23 2) (fld w 16 5) (fld w 13 1) (fld w 10 3) (fld w
        5 5) (fld w 0 5)),
    (decode_LDNT1SB_Z_P_AR_S_x32_unscaled (fld w 23 2) (fld w 16 5) (fld w 13 1) (fld w 10 3) (fld w
        5 5) (fld w 0 5))
  ]

noncomputable def entries (pc : Int) (word : BitVec 32) : List Arm :=
  routes.zipWith (fun r a => ⟨r, a⟩) (actions pc word)

theorem entries_routes (pc : Int) (word : BitVec 32) :
    (entries pc word).map Arm.route = routes := by
  rfl

theorem exactSegment (pc : Int) (word : BitVec 32) :
    __DecodeA64_SVE__seg27 pc word = runSegment word (entries pc word) := by
  unfold __DecodeA64_SVE__seg27 entries routes actions
  simp (config := {decide := true}) only [List.zipWith, runSegment, fld, Guard.test,
    Sail.BitVec.extractLsb, BitVec.extractLsb, Sail.BitVec.castWidth_eq, Nat.reduceSub,
        Nat.reduceAdd,
    singletonSlice, BitVec.extractLsb'_eq_self, Bool.and_assoc, Bool.or_assoc] <;> rfl

end IsaWitness.ModelIface.Decode.Groups.SVE.S27
