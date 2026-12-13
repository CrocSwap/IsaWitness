/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.SimdRouting

@[expose] public section

/-! Scratch probe: SME segment 2 as a route table (D776). -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode.SimdRouting
set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.Groups.SME.S02

def routes : List Route :=
  [
    ⟨.both (.slice 21 11 1292#11) (.slice 2 3 0#3), 2268⟩,
    ⟨.both (.slice 21 11 1293#11) (.slice 2 3 0#3), 2269⟩,
    ⟨.both (.slice 21 11 1284#11) (.slice 2 3 4#3), 2270⟩,
    ⟨.both (.slice 21 11 1285#11) (.slice 2 3 4#3), 2271⟩,
    ⟨.both (.slice 21 11 1292#11) (.slice 2 3 4#3), 2272⟩,
    ⟨.both (.slice 21 11 1293#11) (.slice 2 3 4#3), 2273⟩,
    ⟨.both (.slice 21 11 1286#11) (.slice 3 2 0#2), 2274⟩,
    ⟨.both (.slice 21 11 1287#11) (.slice 3 2 0#2), 2275⟩,
    ⟨.both (.slice 21 11 1294#11) (.slice 3 2 0#2), 2276⟩,
    ⟨.both (.slice 21 11 1295#11) (.slice 3 2 0#2), 2277⟩,
    ⟨.both (.slice 21 11 1286#11) (.slice 3 2 2#2), 2278⟩,
    ⟨.both (.slice 21 11 1287#11) (.slice 3 2 2#2), 2279⟩,
    ⟨.both (.slice 21 11 1294#11) (.slice 3 2 2#2), 2280⟩,
    ⟨.both (.slice 21 11 1295#11) (.slice 3 2 2#2), 2281⟩,
    ⟨.both (.slice 16 16 49152#16) (.slice 4 1 0#1), 2282⟩,
    ⟨.both (.slice 16 16 49216#16) (.slice 4 1 0#1), 2283⟩,
    ⟨.both (.slice 16 16 49280#16) (.slice 4 1 0#1), 2284⟩,
    ⟨.both (.slice 16 16 49344#16) (.slice 4 1 0#1), 2285⟩,
    ⟨.both (.slice 16 16 49345#16) (.slice 4 1 0#1), 2286⟩,
    ⟨.both (.slice 16 16 49154#16) (.slice 9 1 0#1), 2287⟩,
    ⟨.both (.slice 16 16 49218#16) (.slice 9 1 0#1), 2288⟩,
    ⟨.both (.slice 16 16 49282#16) (.slice 9 1 0#1), 2289⟩,
    ⟨.both (.slice 16 16 49346#16) (.slice 9 1 0#1), 2290⟩,
    ⟨.both (.slice 16 16 49347#16) (.slice 9 1 0#1), 2291⟩,
    ⟨.both (.slice 15 17 115200#17) (.both (.slice 10 3 0#3) (.slice 4 1 0#1)), 2292⟩,
    ⟨.both (.slice 15 17 115264#17) (.both (.slice 10 3 0#3) (.slice 4 1 0#1)), 2293⟩,
    ⟨.both (.slice 21 11 1792#11) (.slice 4 1 0#1), 2294⟩,
    ⟨.both (.slice 21 11 1794#11) (.slice 4 1 0#1), 2295⟩,
    ⟨.both (.slice 21 11 1796#11) (.slice 4 1 0#1), 2296⟩,
    ⟨.both (.slice 21 11 1798#11) (.slice 4 1 0#1), 2297⟩,
    ⟨.both (.slice 21 11 1806#11) (.slice 4 1 0#1), 2298⟩,
    ⟨.both (.slice 21 11 1793#11) (.slice 4 1 0#1), 2299⟩,
    ⟨.both (.slice 21 11 1795#11) (.slice 4 1 0#1), 2300⟩,
    ⟨.both (.slice 21 11 1797#11) (.slice 4 1 0#1), 2301⟩,
    ⟨.both (.slice 21 11 1799#11) (.slice 4 1 0#1), 2302⟩,
    ⟨.both (.slice 21 11 1807#11) (.slice 4 1 0#1), 2303⟩
  ]

noncomputable def actions (pc : Int) (w : BitVec 32) : List (SailM Unit) :=
  [
    (decode_USMOPA_ZA_PP_ZZ_32 (fld w 24 1) (fld w 21 1) (fld w 16 5) (fld w 13 3) (fld w 10 3) (fld
        w 5 5) (fld w 4 1) (fld w 0 2)),
    (decode_UMOPA_ZA_PP_ZZ_32 (fld w 24 1) (fld w 21 1) (fld w 16 5) (fld w 13 3) (fld w 10 3) (fld
        w 5 5) (fld w 4 1) (fld w 0 2)),
    (decode_SMOPS_ZA_PP_ZZ_32 (fld w 24 1) (fld w 21 1) (fld w 16 5) (fld w 13 3) (fld w 10 3) (fld
        w 5 5) (fld w 4 1) (fld w 0 2)),
    (decode_SUMOPS_ZA_PP_ZZ_32 (fld w 24 1) (fld w 21 1) (fld w 16 5) (fld w 13 3) (fld w 10 3) (fld
        w 5 5) (fld w 4 1) (fld w 0 2)),
    (decode_USMOPS_ZA_PP_ZZ_32 (fld w 24 1) (fld w 21 1) (fld w 16 5) (fld w 13 3) (fld w 10 3) (fld
        w 5 5) (fld w 4 1) (fld w 0 2)),
    (decode_UMOPS_ZA_PP_ZZ_32 (fld w 24 1) (fld w 21 1) (fld w 16 5) (fld w 13 3) (fld w 10 3) (fld
        w 5 5) (fld w 4 1) (fld w 0 2)),
    (decode_SMOPA_ZA_PP_ZZ_64 (fld w 24 1) (fld w 21 1) (fld w 16 5) (fld w 13 3) (fld w 10 3) (fld
        w 5 5) (fld w 4 1) (fld w 0 3)),
    (decode_SUMOPA_ZA_PP_ZZ_64 (fld w 24 1) (fld w 21 1) (fld w 16 5) (fld w 13 3) (fld w 10 3) (fld
        w 5 5) (fld w 4 1) (fld w 0 3)),
    (decode_USMOPA_ZA_PP_ZZ_64 (fld w 24 1) (fld w 21 1) (fld w 16 5) (fld w 13 3) (fld w 10 3) (fld
        w 5 5) (fld w 4 1) (fld w 0 3)),
    (decode_UMOPA_ZA_PP_ZZ_64 (fld w 24 1) (fld w 21 1) (fld w 16 5) (fld w 13 3) (fld w 10 3) (fld
        w 5 5) (fld w 4 1) (fld w 0 3)),
    (decode_SMOPS_ZA_PP_ZZ_64 (fld w 24 1) (fld w 21 1) (fld w 16 5) (fld w 13 3) (fld w 10 3) (fld
        w 5 5) (fld w 4 1) (fld w 0 3)),
    (decode_SUMOPS_ZA_PP_ZZ_64 (fld w 24 1) (fld w 21 1) (fld w 16 5) (fld w 13 3) (fld w 10 3) (fld
        w 5 5) (fld w 4 1) (fld w 0 3)),
    (decode_USMOPS_ZA_PP_ZZ_64 (fld w 24 1) (fld w 21 1) (fld w 16 5) (fld w 13 3) (fld w 10 3) (fld
        w 5 5) (fld w 4 1) (fld w 0 3)),
    (decode_UMOPS_ZA_PP_ZZ_64 (fld w 24 1) (fld w 21 1) (fld w 16 5) (fld w 13 3) (fld w 10 3) (fld
        w 5 5) (fld w 4 1) (fld w 0 3)),
    (decode_MOVA_ZA_P_RZ_B (fld w 22 2) (fld w 16 1) (fld w 15 1) (fld w 13 2) (fld w 10 3) (fld w 5
        5) (fld w 0 4)),
    (decode_MOVA_ZA_P_RZ_H (fld w 22 2) (fld w 16 1) (fld w 15 1) (fld w 13 2) (fld w 10 3) (fld w 5
        5) (fld w 3 1) (fld w 0 3)),
    (decode_MOVA_ZA_P_RZ_W (fld w 22 2) (fld w 16 1) (fld w 15 1) (fld w 13 2) (fld w 10 3) (fld w 5
        5) (fld w 2 2) (fld w 0 2)),
    (decode_MOVA_ZA_P_RZ_D (fld w 22 2) (fld w 16 1) (fld w 15 1) (fld w 13 2) (fld w 10 3) (fld w 5
        5) (fld w 1 3) (fld w 0 1)),
    (decode_MOVA_ZA_P_RZ_Q (fld w 22 2) (fld w 16 1) (fld w 15 1) (fld w 13 2) (fld w 10 3) (fld w 5
        5) (fld w 0 4)),
    (decode_MOVA_Z_P_RZA_B (fld w 22 2) (fld w 16 1) (fld w 15 1) (fld w 13 2) (fld w 10 3) (fld w 5
        4) (fld w 0 5)),
    (decode_MOVA_Z_P_RZA_H (fld w 22 2) (fld w 16 1) (fld w 15 1) (fld w 13 2) (fld w 10 3) (fld w 8
        1) (fld w 5 3) (fld w 0 5)),
    (decode_MOVA_Z_P_RZA_W (fld w 22 2) (fld w 16 1) (fld w 15 1) (fld w 13 2) (fld w 10 3) (fld w 7
        2) (fld w 5 2) (fld w 0 5)),
    (decode_MOVA_Z_P_RZA_D (fld w 22 2) (fld w 16 1) (fld w 15 1) (fld w 13 2) (fld w 10 3) (fld w 6
        3) (fld w 5 1) (fld w 0 5)),
    (decode_MOVA_Z_P_RZA_Q (fld w 22 2) (fld w 16 1) (fld w 15 1) (fld w 13 2) (fld w 10 3) (fld w 5
        4) (fld w 0 5)),
    (decode_LDR_ZA_RI__ (fld w 13 2) (fld w 5 5) (fld w 0 4)),
    (decode_STR_ZA_RI__ (fld w 13 2) (fld w 5 5) (fld w 0 4)),
    (decode_LD1B_ZA_P_RRR__ (fld w 22 2) (fld w 16 5) (fld w 15 1) (fld w 13 2) (fld w 10 3) (fld w
        5 5) (fld w 0 4)),
    (decode_LD1H_ZA_P_RRR__ (fld w 22 2) (fld w 16 5) (fld w 15 1) (fld w 13 2) (fld w 10 3) (fld w
        5 5) (fld w 3 1) (fld w 0 3)),
    (decode_LD1W_ZA_P_RRR__ (fld w 22 2) (fld w 16 5) (fld w 15 1) (fld w 13 2) (fld w 10 3) (fld w
        5 5) (fld w 2 2) (fld w 0 2)),
    (decode_LD1D_ZA_P_RRR__ (fld w 22 2) (fld w 16 5) (fld w 15 1) (fld w 13 2) (fld w 10 3) (fld w
        5 5) (fld w 1 3) (fld w 0 1)),
    (decode_LD1Q_ZA_P_RRR__ (fld w 16 5) (fld w 15 1) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 0
        4)),
    (decode_ST1B_ZA_P_RRR__ (fld w 22 2) (fld w 16 5) (fld w 15 1) (fld w 13 2) (fld w 10 3) (fld w
        5 5) (fld w 0 4)),
    (decode_ST1H_ZA_P_RRR__ (fld w 22 2) (fld w 16 5) (fld w 15 1) (fld w 13 2) (fld w 10 3) (fld w
        5 5) (fld w 3 1) (fld w 0 3)),
    (decode_ST1W_ZA_P_RRR__ (fld w 22 2) (fld w 16 5) (fld w 15 1) (fld w 13 2) (fld w 10 3) (fld w
        5 5) (fld w 2 2) (fld w 0 2)),
    (decode_ST1D_ZA_P_RRR__ (fld w 22 2) (fld w 16 5) (fld w 15 1) (fld w 13 2) (fld w 10 3) (fld w
        5 5) (fld w 1 3) (fld w 0 1)),
    (decode_ST1Q_ZA_P_RRR__ (fld w 16 5) (fld w 15 1) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 0
        4))
  ]

noncomputable def entries (pc : Int) (word : BitVec 32) : List Arm :=
  routes.zipWith (fun r a => ⟨r, a⟩) (actions pc word)

theorem entries_routes (pc : Int) (word : BitVec 32) :
    (entries pc word).map Arm.route = routes := by
  rfl

theorem exactSegment (pc : Int) (word : BitVec 32) :
    __DecodeA64_SME__seg2 pc word = runSegment word (entries pc word) := by
  unfold __DecodeA64_SME__seg2 entries routes actions
  simp (config := {decide := true}) only [List.zipWith, runSegment, fld, Guard.test,
    Sail.BitVec.extractLsb, BitVec.extractLsb, Sail.BitVec.castWidth_eq, Nat.reduceSub,
        Nat.reduceAdd,
    singletonSlice, BitVec.extractLsb'_eq_self, Bool.and_assoc, Bool.or_assoc] <;> rfl

end IsaWitness.ModelIface.Decode.Groups.SME.S02
