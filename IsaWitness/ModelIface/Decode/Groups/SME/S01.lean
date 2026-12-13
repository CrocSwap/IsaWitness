/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.SimdRouting

@[expose] public section

/-! Scratch probe: SME segment 1 as a route table (D776). -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode.SimdRouting
set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.Groups.SME.S01

def routes : List Route :=
  [
    ⟨.both (.slice 20 12 2564#12) (.both (.slice 13 3 5#3) (.slice 0 2 0#2)), 2231⟩,
    ⟨.both (.slice 20 12 2564#12) (.both (.slice 13 3 6#3) (.slice 0 2 0#2)), 2232⟩,
    ⟨.both (.slice 20 12 2564#12) (.both (.slice 13 3 7#3) (.slice 0 2 0#2)), 2233⟩,
    ⟨.both (.slice 20 12 2564#12) (.both (.slice 13 3 0#3) (.slice 0 1 1#1)), 2234⟩,
    ⟨.both (.slice 20 12 2564#12) (.both (.slice 13 3 1#3) (.slice 0 1 1#1)), 2235⟩,
    ⟨.both (.slice 20 12 2564#12) (.both (.slice 13 3 2#3) (.slice 0 1 1#1)), 2236⟩,
    ⟨.both (.slice 20 12 2564#12) (.both (.slice 13 3 3#3) (.slice 0 1 1#1)), 2237⟩,
    ⟨.both (.slice 20 12 2564#12) (.both (.slice 13 3 4#3) (.slice 0 2 1#2)), 2238⟩,
    ⟨.both (.slice 20 12 2564#12) (.both (.slice 13 3 5#3) (.slice 0 2 1#2)), 2239⟩,
    ⟨.both (.slice 20 12 2564#12) (.both (.slice 13 3 6#3) (.slice 0 2 1#2)), 2240⟩,
    ⟨.both (.slice 20 12 2564#12) (.both (.slice 13 3 7#3) (.slice 0 2 1#2)), 2241⟩,
    ⟨.both (.slice 20 12 2566#12) (.both (.slice 13 3 0#3) (.slice 0 1 0#1)), 2242⟩,
    ⟨.both (.slice 20 12 2566#12) (.both (.slice 13 3 1#3) (.slice 0 1 0#1)), 2243⟩,
    ⟨.both (.slice 20 12 2566#12) (.both (.slice 13 3 2#3) (.slice 0 1 0#1)), 2244⟩,
    ⟨.both (.slice 20 12 2566#12) (.both (.slice 13 3 3#3) (.slice 0 1 0#1)), 2245⟩,
    ⟨.both (.slice 20 12 2566#12) (.both (.slice 13 3 4#3) (.slice 0 2 0#2)), 2246⟩,
    ⟨.both (.slice 20 12 2566#12) (.both (.slice 13 3 5#3) (.slice 0 2 0#2)), 2247⟩,
    ⟨.both (.slice 20 12 2566#12) (.both (.slice 13 3 6#3) (.slice 0 2 0#2)), 2248⟩,
    ⟨.both (.slice 20 12 2566#12) (.both (.slice 13 3 7#3) (.slice 0 2 0#2)), 2249⟩,
    ⟨.both (.slice 20 12 2566#12) (.both (.slice 13 3 0#3) (.slice 0 1 1#1)), 2250⟩,
    ⟨.both (.slice 20 12 2566#12) (.both (.slice 13 3 1#3) (.slice 0 1 1#1)), 2251⟩,
    ⟨.both (.slice 20 12 2566#12) (.both (.slice 13 3 2#3) (.slice 0 1 1#1)), 2252⟩,
    ⟨.both (.slice 20 12 2566#12) (.both (.slice 13 3 3#3) (.slice 0 1 1#1)), 2253⟩,
    ⟨.both (.slice 20 12 2566#12) (.both (.slice 13 3 4#3) (.slice 0 2 1#2)), 2254⟩,
    ⟨.both (.slice 20 12 2566#12) (.both (.slice 13 3 5#3) (.slice 0 2 1#2)), 2255⟩,
    ⟨.both (.slice 20 12 2566#12) (.both (.slice 13 3 6#3) (.slice 0 2 1#2)), 2256⟩,
    ⟨.both (.slice 20 12 2566#12) (.both (.slice 13 3 7#3) (.slice 0 2 1#2)), 2257⟩,
    ⟨.both (.slice 21 11 1028#11) (.slice 2 3 0#3), 2258⟩,
    ⟨.both (.slice 21 11 1028#11) (.slice 2 3 4#3), 2259⟩,
    ⟨.both (.slice 21 11 1030#11) (.slice 3 2 0#2), 2260⟩,
    ⟨.both (.slice 21 11 1030#11) (.slice 3 2 2#2), 2261⟩,
    ⟨.both (.slice 21 11 1036#11) (.slice 2 3 0#3), 2262⟩,
    ⟨.both (.slice 21 11 1036#11) (.slice 2 3 4#3), 2263⟩,
    ⟨.both (.slice 21 11 1037#11) (.slice 2 3 0#3), 2264⟩,
    ⟨.both (.slice 21 11 1037#11) (.slice 2 3 4#3), 2265⟩,
    ⟨.both (.slice 21 11 1284#11) (.slice 2 3 0#3), 2266⟩,
    ⟨.both (.slice 21 11 1285#11) (.slice 2 3 0#3), 2267⟩
  ]

noncomputable def actions {real : Type} [Sail.SailReal real] (pc : Int) (w : BitVec
    32) : List (SailM Unit) :=
  [
    (decode_LD1H_MZ_P_BI_4 (fld w 16 4) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 2 3) (fld w 0
        1)),
    (decode_LD1W_MZ_P_BI_4 (fld w 16 4) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 2 3) (fld w 0
        1)),
    (decode_LD1D_MZ_P_BI_4 (fld w 16 4) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 2 3) (fld w 0
        1)),
    (decode_LDNT1B_MZ_P_BI_2 (fld w 16 4) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 1 4) (fld w 0
        1)),
    (decode_LDNT1H_MZ_P_BI_2 (fld w 16 4) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 1 4) (fld w 0
        1)),
    (decode_LDNT1W_MZ_P_BI_2 (fld w 16 4) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 1 4) (fld w 0
        1)),
    (decode_LDNT1D_MZ_P_BI_2 (fld w 16 4) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 1 4) (fld w 0
        1)),
    (decode_LDNT1B_MZ_P_BI_4 (fld w 16 4) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 2 3) (fld w 0
        1)),
    (decode_LDNT1H_MZ_P_BI_4 (fld w 16 4) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 2 3) (fld w 0
        1)),
    (decode_LDNT1W_MZ_P_BI_4 (fld w 16 4) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 2 3) (fld w 0
        1)),
    (decode_LDNT1D_MZ_P_BI_4 (fld w 16 4) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 2 3) (fld w 0
        1)),
    (decode_ST1B_MZ_P_BI_2 (fld w 16 4) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 1 4) (fld w 0
        1)),
    (decode_ST1H_MZ_P_BI_2 (fld w 16 4) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 1 4) (fld w 0
        1)),
    (decode_ST1W_MZ_P_BI_2 (fld w 16 4) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 1 4) (fld w 0
        1)),
    (decode_ST1D_MZ_P_BI_2 (fld w 16 4) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 1 4) (fld w 0
        1)),
    (decode_ST1B_MZ_P_BI_4 (fld w 16 4) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 2 3) (fld w 0
        1)),
    (decode_ST1H_MZ_P_BI_4 (fld w 16 4) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 2 3) (fld w 0
        1)),
    (decode_ST1W_MZ_P_BI_4 (fld w 16 4) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 2 3) (fld w 0
        1)),
    (decode_ST1D_MZ_P_BI_4 (fld w 16 4) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 2 3) (fld w 0
        1)),
    (decode_STNT1B_MZ_P_BI_2 (fld w 16 4) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 1 4) (fld w 0
        1)),
    (decode_STNT1H_MZ_P_BI_2 (fld w 16 4) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 1 4) (fld w 0
        1)),
    (decode_STNT1W_MZ_P_BI_2 (fld w 16 4) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 1 4) (fld w 0
        1)),
    (decode_STNT1D_MZ_P_BI_2 (fld w 16 4) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 1 4) (fld w 0
        1)),
    (decode_STNT1B_MZ_P_BI_4 (fld w 16 4) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 2 3) (fld w 0
        1)),
    (decode_STNT1H_MZ_P_BI_4 (fld w 16 4) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 2 3) (fld w 0
        1)),
    (decode_STNT1W_MZ_P_BI_4 (fld w 16 4) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 2 3) (fld w 0
        1)),
    (decode_STNT1D_MZ_P_BI_4 (fld w 16 4) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 2 3) (fld w 0
        1)),
    (decode_FMOPA_ZA_PP_ZZ_32 (fld w 16 5) (fld w 13 3) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld w
        0 2)),
    (decode_FMOPS_ZA_PP_ZZ_32 (fld w 16 5) (fld w 13 3) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld w
        0 2)),
    (decode_FMOPA_ZA_PP_ZZ_64 (fld w 16 5) (fld w 13 3) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld w
        0 3)),
    (decode_FMOPS_ZA_PP_ZZ_64 (fld w 16 5) (fld w 13 3) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld w
        0 3)),
    (decode_BFMOPA_ZA32_PP_ZZ__ (fld w 16 5) (fld w 13 3) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld
        w 0 2)),
    (decode_BFMOPS_ZA32_PP_ZZ__ (fld w 16 5) (fld w 13 3) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld
        w 0 2)),
    (decode_FMOPA_ZA32_PP_ZZ_16 (fld w 16 5) (fld w 13 3) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld
        w 0 2)),
    (decode_FMOPS_ZA32_PP_ZZ_16 (fld w 16 5) (fld w 13 3) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld
        w 0 2)),
    (decode_SMOPA_ZA_PP_ZZ_32 (fld w 24 1) (fld w 21 1) (fld w 16 5) (fld w 13 3) (fld w 10 3) (fld
        w 5 5) (fld w 4 1) (fld w 0 2)),
    (decode_SUMOPA_ZA_PP_ZZ_32 (fld w 24 1) (fld w 21 1) (fld w 16 5) (fld w 13 3) (fld w 10 3) (fld
        w 5 5) (fld w 4 1) (fld w 0 2))
  ]

noncomputable def entries {real : Type} [Sail.SailReal real] (pc : Int) (word : BitVec
    32) : List Arm :=
  routes.zipWith (fun r a => ⟨r, a⟩) (actions (real := real) pc word)

theorem entries_routes {real : Type} [Sail.SailReal real] (pc : Int) (word : BitVec 32) :
    (entries (real := real) pc word).map Arm.route = routes := by
  rfl

theorem exactSegment {real : Type} [Sail.SailReal real] (pc : Int) (word : BitVec 32) :
    __DecodeA64_SME__seg1 (real := real) pc word = runSegment word (entries (real :=
        real) pc word) := by
  unfold __DecodeA64_SME__seg1 entries routes actions
  simp (config := {decide := true}) only [List.zipWith, runSegment, fld, Guard.test,
    Sail.BitVec.extractLsb, BitVec.extractLsb, Sail.BitVec.castWidth_eq, Nat.reduceSub,
        Nat.reduceAdd,
    singletonSlice, BitVec.extractLsb'_eq_self, Bool.and_assoc, Bool.or_assoc] <;> rfl

end IsaWitness.ModelIface.Decode.Groups.SME.S01
