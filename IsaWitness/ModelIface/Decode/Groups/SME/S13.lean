/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.SimdRouting

@[expose] public section

/-! Scratch probe: SME segment 13 as a route table (D776). -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode.SimdRouting
set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.Groups.SME.S13

def routes : List Route :=
  [
    ⟨.both (.slice 24 8 193#8) (.both (.slice 20 2 2#2) (.both (.slice 5 11 1344#11) (.slice 0 2
        1#2))), 2650⟩,
    ⟨.both (.slice 24 8 193#8) (.both (.slice 20 2 2#2) (.both (.slice 5 11 1344#11) (.slice 0 2
        0#2))), 2651⟩,
    ⟨.both (.slice 24 8 193#8) (.both (.slice 21 1 1#1) (.both (.slice 5 12 1409#12) (.slice 0 1
        1#1))), 2652⟩,
    ⟨.both (.slice 24 8 193#8) (.both (.slice 21 1 1#1) (.both (.slice 5 12 1409#12) (.slice 0 1
        0#1))), 2653⟩,
    ⟨.both (.slice 24 8 193#8) (.both (.slice 20 2 2#2) (.both (.slice 5 11 1281#11) (.slice 0 1
        1#1))), 2654⟩,
    ⟨.both (.slice 24 8 193#8) (.both (.slice 20 2 2#2) (.both (.slice 5 11 1281#11) (.slice 0 1
        0#1))), 2655⟩,
    ⟨.both (.slice 24 8 193#8) (.both (.slice 21 1 1#1) (.both (.slice 5 13 1473#13) (.slice 0 2
        1#2))), 2656⟩,
    ⟨.both (.slice 24 8 193#8) (.both (.slice 21 1 1#1) (.both (.slice 5 13 1473#13) (.slice 0 2
        0#2))), 2657⟩,
    ⟨.both (.slice 24 8 193#8) (.both (.slice 20 2 2#2) (.both (.slice 5 11 1345#11) (.slice 0 2
        1#2))), 2658⟩,
    ⟨.both (.slice 24 8 193#8) (.both (.slice 20 2 2#2) (.both (.slice 5 11 1345#11) (.slice 0 2
        0#2))), 2659⟩,
    ⟨.both (.slice 24 8 193#8) (.both (.slice 21 1 1#1) (.both (.slice 5 12 1425#12) (.slice 0 1
        1#1))), 2660⟩,
    ⟨.both (.slice 24 8 193#8) (.both (.slice 21 1 1#1) (.both (.slice 5 12 1425#12) (.slice 0 1
        0#1))), 2661⟩,
    ⟨.both (.slice 24 8 193#8) (.both (.slice 20 2 2#2) (.both (.slice 5 11 1297#11) (.slice 0 1
        1#1))), 2662⟩,
    ⟨.both (.slice 24 8 193#8) (.both (.slice 20 2 2#2) (.both (.slice 5 11 1297#11) (.slice 0 1
        0#1))), 2663⟩,
    ⟨.both (.slice 24 8 193#8) (.both (.slice 21 1 1#1) (.both (.slice 5 13 1489#13) (.slice 0 2
        1#2))), 2664⟩,
    ⟨.both (.slice 24 8 193#8) (.both (.slice 21 1 1#1) (.both (.slice 5 13 1489#13) (.slice 0 2
        0#2))), 2665⟩,
    ⟨.both (.slice 24 8 193#8) (.both (.slice 20 2 2#2) (.both (.slice 5 11 1361#11) (.slice 0 2
        1#2))), 2666⟩,
    ⟨.both (.slice 24 8 193#8) (.both (.slice 20 2 2#2) (.both (.slice 5 11 1361#11) (.slice 0 2
        0#2))), 2667⟩,
    ⟨.both (.slice 24 8 193#8) (.both (.slice 21 1 1#1) (.both (.slice 5 12 1440#12) (.slice 0 1
        0#1))), 2668⟩,
    ⟨.both (.slice 24 8 193#8) (.both (.slice 20 2 2#2) (.both (.slice 5 11 1312#11) (.slice 0 1
        0#1))), 2669⟩,
    ⟨.both (.slice 24 8 193#8) (.both (.slice 21 1 1#1) (.both (.slice 5 13 1504#13) (.slice 0 2
        0#2))), 2670⟩,
    ⟨.both (.slice 24 8 193#8) (.both (.slice 20 2 2#2) (.both (.slice 5 11 1376#11) (.slice 0 2
        0#2))), 2671⟩,
    ⟨.both (.slice 24 8 193#8) (.both (.slice 20 2 2#2) (.both (.slice 5 11 1304#11) (.slice 0 1
        0#1))), 2672⟩,
    ⟨.both (.slice 24 8 193#8) (.both (.slice 20 2 2#2) (.both (.slice 5 11 1368#11) (.slice 0 2
        0#2))), 2673⟩,
    ⟨.both (.slice 24 8 193#8) (.both (.slice 21 1 1#1) (.both (.slice 10 6 49#6) (.slice 0 1
        1#1))), 2674⟩,
    ⟨.both (.slice 24 8 193#8) (.both (.slice 21 1 1#1) (.both (.slice 10 6 49#6) (.slice 0 1
        0#1))), 2675⟩,
    ⟨.both (.slice 24 8 193#8) (.both (.slice 21 1 1#1) (.both (.slice 10 6 51#6) (.slice 0 2
        1#2))), 2676⟩,
    ⟨.both (.slice 24 8 193#8) (.both (.slice 21 1 1#1) (.both (.slice 10 6 51#6) (.slice 0 2
        0#2))), 2677⟩,
    ⟨.both (.slice 24 8 193#8) (.both (.slice 10 12 2424#12) (.slice 0 1 1#1)), 2678⟩,
    ⟨.both (.slice 24 8 193#8) (.both (.slice 10 12 2424#12) (.slice 0 1 0#1)), 2679⟩,
    ⟨.both (.slice 24 8 193#8) (.both (.slice 10 12 3448#12) (.both (.slice 5 1 0#1) (.slice 0 2
        1#2))), 2680⟩,
    ⟨.both (.slice 24 8 193#8) (.both (.slice 10 12 3448#12) (.both (.slice 5 1 0#1) (.slice 0 2
        0#2))), 2681⟩,
    ⟨.both (.slice 20 12 3102#12) (.both (.slice 10 6 53#6) (.slice 5 1 0#1)), 2682⟩,
    ⟨.both (.slice 20 12 3102#12) (.both (.slice 10 6 53#6) (.slice 5 1 1#1)), 2683⟩,
    ⟨.both (.slice 20 12 3103#12) (.both (.slice 10 6 53#6) (.slice 5 1 0#1)), 2684⟩,
    ⟨.both (.slice 24 8 193#8) (.both (.slice 21 1 1#1) (.both (.slice 10 6 55#6) (.slice 5 2
        0#2))), 2685⟩,
    ⟨.both (.slice 24 8 193#8) (.both (.slice 21 1 1#1) (.both (.slice 10 6 55#6) (.slice 5 2
        1#2))), 2686⟩,
    ⟨.both (.slice 24 8 193#8) (.both (.slice 21 1 1#1) (.both (.slice 10 6 55#6) (.slice 5 2
        2#2))), 2687⟩,
    ⟨.both (.slice 24 8 193#8) (.both (.slice 21 1 1#1) (.both (.slice 10 6 54#6) (.slice 5 2
        0#2))), 2688⟩,
    ⟨.both (.slice 24 8 193#8) (.both (.slice 21 1 1#1) (.both (.slice 10 6 54#6) (.slice 5 2
        1#2))), 2689⟩
  ]

noncomputable def actions (pc : Int) (w : BitVec 32) : List (SailM Unit) :=
  [
    (decode_UMAX_MZ_ZZV_4x1 (fld w 22 2) (fld w 16 4) (fld w 2 3) (fld w 0 1)),
    (decode_SMAX_MZ_ZZV_4x1 (fld w 22 2) (fld w 16 4) (fld w 2 3) (fld w 0 1)),
    (decode_UMIN_MZ_ZZW_2x2 (fld w 22 2) (fld w 17 4) (fld w 1 4) (fld w 0 1)),
    (decode_SMIN_MZ_ZZW_2x2 (fld w 22 2) (fld w 17 4) (fld w 1 4) (fld w 0 1)),
    (decode_UMIN_MZ_ZZV_2x1 (fld w 22 2) (fld w 16 4) (fld w 1 4) (fld w 0 1)),
    (decode_SMIN_MZ_ZZV_2x1 (fld w 22 2) (fld w 16 4) (fld w 1 4) (fld w 0 1)),
    (decode_UMIN_MZ_ZZW_4x4 (fld w 22 2) (fld w 18 3) (fld w 2 3) (fld w 0 1)),
    (decode_SMIN_MZ_ZZW_4x4 (fld w 22 2) (fld w 18 3) (fld w 2 3) (fld w 0 1)),
    (decode_UMIN_MZ_ZZV_4x1 (fld w 22 2) (fld w 16 4) (fld w 2 3) (fld w 0 1)),
    (decode_SMIN_MZ_ZZV_4x1 (fld w 22 2) (fld w 16 4) (fld w 2 3) (fld w 0 1)),
    (decode_URSHL_MZ_ZZW_2x2 (fld w 22 2) (fld w 17 4) (fld w 1 4) (fld w 0 1)),
    (decode_SRSHL_MZ_ZZW_2x2 (fld w 22 2) (fld w 17 4) (fld w 1 4) (fld w 0 1)),
    (decode_URSHL_MZ_ZZV_2x1 (fld w 22 2) (fld w 16 4) (fld w 1 4) (fld w 0 1)),
    (decode_SRSHL_MZ_ZZV_2x1 (fld w 22 2) (fld w 16 4) (fld w 1 4) (fld w 0 1)),
    (decode_URSHL_MZ_ZZW_4x4 (fld w 22 2) (fld w 18 3) (fld w 2 3) (fld w 0 1)),
    (decode_SRSHL_MZ_ZZW_4x4 (fld w 22 2) (fld w 18 3) (fld w 2 3) (fld w 0 1)),
    (decode_URSHL_MZ_ZZV_4x1 (fld w 22 2) (fld w 16 4) (fld w 2 3) (fld w 0 1)),
    (decode_SRSHL_MZ_ZZV_4x1 (fld w 22 2) (fld w 16 4) (fld w 2 3) (fld w 0 1)),
    (decode_SQDMULH_MZ_ZZW_2x2 (fld w 22 2) (fld w 17 4) (fld w 1 4)),
    (decode_SQDMULH_MZ_ZZV_2x1 (fld w 22 2) (fld w 16 4) (fld w 1 4)),
    (decode_SQDMULH_MZ_ZZW_4x4 (fld w 22 2) (fld w 18 3) (fld w 2 3)),
    (decode_SQDMULH_MZ_ZZV_4x1 (fld w 22 2) (fld w 16 4) (fld w 2 3)),
    (decode_ADD_MZ_ZZV_2x1 (fld w 22 2) (fld w 16 4) (fld w 1 4)),
    (decode_ADD_MZ_ZZV_4x1 (fld w 22 2) (fld w 16 4) (fld w 2 3)),
    (decode_UCLAMP_MZ_ZZ_2 (fld w 22 2) (fld w 16 5) (fld w 5 5) (fld w 1 4) (fld w 0 1)),
    (decode_SCLAMP_MZ_ZZ_2 (fld w 22 2) (fld w 16 5) (fld w 5 5) (fld w 1 4) (fld w 0 1)),
    (decode_UCLAMP_MZ_ZZ_4 (fld w 22 2) (fld w 16 5) (fld w 5 5) (fld w 2 3) (fld w 0 1)),
    (decode_SCLAMP_MZ_ZZ_4 (fld w 22 2) (fld w 16 5) (fld w 5 5) (fld w 2 3) (fld w 0 1)),
    (decode_UUNPK_MZ_Z_2 (fld w 22 2) (fld w 5 5) (fld w 1 4) (fld w 0 1)),
    (decode_SUNPK_MZ_Z_2 (fld w 22 2) (fld w 5 5) (fld w 1 4) (fld w 0 1)),
    (decode_UUNPK_MZ_Z_4 (fld w 22 2) (fld w 6 4) (fld w 2 3) (fld w 0 1)),
    (decode_SUNPK_MZ_Z_4 (fld w 22 2) (fld w 6 4) (fld w 2 3) (fld w 0 1)),
    (decode_SQRSHR_Z_MZ2__ (fld w 16 4) (fld w 6 4) (fld w 5 1) (fld w 0 5)),
    (decode_UQRSHR_Z_MZ2__ (fld w 16 4) (fld w 6 4) (fld w 5 1) (fld w 0 5)),
    (decode_SQRSHRU_Z_MZ2__ (fld w 16 4) (fld w 6 4) (fld w 5 1) (fld w 0 5)),
    (decode_SQRSHRN_Z_MZ4__ (fld w 22 2) (fld w 16 5) (fld w 10 1) (fld w 7 3) (fld w 5 1) (fld w 0
        5)),
    (decode_UQRSHRN_Z_MZ4__ (fld w 22 2) (fld w 16 5) (fld w 10 1) (fld w 7 3) (fld w 5 1) (fld w 0
        5)),
    (decode_SQRSHRUN_Z_MZ4__ (fld w 22 2) (fld w 16 5) (fld w 10 1) (fld w 7 3) (fld w 5 1) (fld w 0
        5)),
    (decode_SQRSHR_Z_MZ4__ (fld w 22 2) (fld w 16 5) (fld w 10 1) (fld w 7 3) (fld w 5 1) (fld w 0
        5)),
    (decode_UQRSHR_Z_MZ4__ (fld w 22 2) (fld w 16 5) (fld w 10 1) (fld w 7 3) (fld w 5 1) (fld w 0
        5))
  ]

noncomputable def entries (pc : Int) (word : BitVec 32) : List Arm :=
  routes.zipWith (fun r a => ⟨r, a⟩) (actions pc word)

theorem entries_routes (pc : Int) (word : BitVec 32) :
    (entries pc word).map Arm.route = routes := by
  rfl

theorem exactSegment (pc : Int) (word : BitVec 32) :
    __DecodeA64_SME__seg13 pc word = runSegment word (entries pc word) := by
  unfold __DecodeA64_SME__seg13 entries routes actions
  simp (config := {decide := true}) only [List.zipWith, runSegment, fld, Guard.test,
    Sail.BitVec.extractLsb, BitVec.extractLsb, Sail.BitVec.castWidth_eq, Nat.reduceSub,
        Nat.reduceAdd,
    singletonSlice, BitVec.extractLsb'_eq_self, Bool.and_assoc, Bool.or_assoc] <;> rfl

end IsaWitness.ModelIface.Decode.Groups.SME.S13
