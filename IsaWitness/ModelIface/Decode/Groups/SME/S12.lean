/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.SimdRouting

@[expose] public section

/-! Scratch probe: SME segment 12 as a route table (D776). -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode.SimdRouting
set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.Groups.SME.S12

def routes : List Route :=
  [
    ⟨.both (.slice 21 11 1551#11) (.both (.slice 15 2 0#2) (.both (.slice 10 3 2#3) (.slice 2 4
        6#4))), 2617⟩,
    ⟨.both (.slice 21 11 1551#11) (.both (.slice 15 2 0#2) (.both (.slice 10 3 2#3) (.slice 2 4
        0#4))), 2618⟩,
    ⟨.both (.slice 21 11 1551#11) (.both (.slice 15 2 0#2) (.both (.slice 10 3 2#3) (.slice 2 4
        2#4))), 2619⟩,
    ⟨.both (.slice 20 12 3094#12) (.both (.slice 15 1 0#1) (.both (.slice 10 3 2#3) (.slice 2 3
        4#3))), 2620⟩,
    ⟨.both (.slice 20 12 3094#12) (.both (.slice 15 1 0#1) (.both (.slice 10 3 2#3) (.slice 2 3
        6#3))), 2621⟩,
    ⟨.both (.slice 20 12 3094#12) (.both (.slice 15 1 0#1) (.both (.slice 10 3 2#3) (.slice 2 3
        0#3))), 2622⟩,
    ⟨.both (.slice 20 12 3094#12) (.both (.slice 15 1 0#1) (.both (.slice 10 3 2#3) (.slice 2 3
        2#3))), 2623⟩,
    ⟨.both (.slice 21 11 1551#11) (.both (.slice 15 3 2#3) (.both (.slice 10 3 2#3) (.slice 2 5
        4#5))), 2624⟩,
    ⟨.both (.slice 21 11 1551#11) (.both (.slice 15 3 2#3) (.both (.slice 10 3 2#3) (.slice 2 5
        6#5))), 2625⟩,
    ⟨.both (.slice 21 11 1551#11) (.both (.slice 15 3 2#3) (.both (.slice 10 3 2#3) (.slice 2 5
        0#5))), 2626⟩,
    ⟨.both (.slice 21 11 1551#11) (.both (.slice 15 3 2#3) (.both (.slice 10 3 2#3) (.slice 2 5
        2#5))), 2627⟩,
    ⟨.both (.slice 20 12 3095#12) (.both (.slice 15 1 0#1) (.both (.slice 10 3 2#3) (.slice 2 3
        4#3))), 2628⟩,
    ⟨.both (.slice 20 12 3095#12) (.both (.slice 15 1 0#1) (.both (.slice 10 3 2#3) (.slice 2 3
        6#3))), 2629⟩,
    ⟨.both (.slice 20 12 3095#12) (.both (.slice 15 1 0#1) (.both (.slice 10 3 2#3) (.slice 2 3
        0#3))), 2630⟩,
    ⟨.both (.slice 20 12 3095#12) (.both (.slice 15 1 0#1) (.both (.slice 10 3 2#3) (.slice 2 3
        2#3))), 2631⟩,
    ⟨.both (.slice 20 12 3100#12) (.both (.slice 12 1 1#1) (.slice 3 2 2#2)), 2632⟩,
    ⟨.both (.slice 20 12 3100#12) (.both (.slice 12 1 1#1) (.slice 3 2 3#2)), 2633⟩,
    ⟨.both (.slice 20 12 3100#12) (.both (.slice 12 1 1#1) (.slice 3 2 0#2)), 2634⟩,
    ⟨.both (.slice 20 12 3100#12) (.both (.slice 12 1 1#1) (.slice 3 2 1#2)), 2635⟩,
    ⟨.both (.slice 20 12 3101#12) (.both (.slice 15 1 0#1) (.both (.slice 12 1 1#1) (.slice 3 3
        2#3))), 2636⟩,
    ⟨.both (.slice 20 12 3101#12) (.both (.slice 15 1 0#1) (.both (.slice 12 1 1#1) (.slice 3 3
        3#3))), 2637⟩,
    ⟨.both (.slice 20 12 3101#12) (.both (.slice 15 1 0#1) (.both (.slice 12 1 1#1) (.slice 3 3
        0#3))), 2638⟩,
    ⟨.both (.slice 20 12 3101#12) (.both (.slice 15 1 0#1) (.both (.slice 12 1 1#1) (.slice 3 3
        1#3))), 2639⟩,
    ⟨.both (.slice 20 12 3101#12) (.both (.slice 15 1 1#1) (.both (.slice 12 1 1#1) (.slice 3 4
        2#4))), 2640⟩,
    ⟨.both (.slice 20 12 3101#12) (.both (.slice 15 1 1#1) (.both (.slice 12 1 1#1) (.slice 3 4
        3#4))), 2641⟩,
    ⟨.both (.slice 20 12 3101#12) (.both (.slice 15 1 1#1) (.both (.slice 12 1 1#1) (.slice 3 4
        0#4))), 2642⟩,
    ⟨.both (.slice 20 12 3101#12) (.both (.slice 15 1 1#1) (.both (.slice 12 1 1#1) (.slice 3 4
        1#4))), 2643⟩,
    ⟨.both (.slice 24 8 193#8) (.both (.slice 21 1 1#1) (.both (.slice 5 12 1408#12) (.slice 0 1
        1#1))), 2644⟩,
    ⟨.both (.slice 24 8 193#8) (.both (.slice 21 1 1#1) (.both (.slice 5 12 1408#12) (.slice 0 1
        0#1))), 2645⟩,
    ⟨.both (.slice 24 8 193#8) (.both (.slice 20 2 2#2) (.both (.slice 5 11 1280#11) (.slice 0 1
        1#1))), 2646⟩,
    ⟨.both (.slice 24 8 193#8) (.both (.slice 20 2 2#2) (.both (.slice 5 11 1280#11) (.slice 0 1
        0#1))), 2647⟩,
    ⟨.both (.slice 24 8 193#8) (.both (.slice 21 1 1#1) (.both (.slice 5 13 1472#13) (.slice 0 2
        1#2))), 2648⟩,
    ⟨.both (.slice 24 8 193#8) (.both (.slice 21 1 1#1) (.both (.slice 5 13 1472#13) (.slice 0 2
        0#2))), 2649⟩
  ]

noncomputable def actions (pc : Int) (w : BitVec 32) : List (SailM Unit) :=
  [
    (decode_UMLSL_ZA_ZZW_2x2 (fld w 17 4) (fld w 13 2) (fld w 6 4) (fld w 4 1) (fld w 3 1) (fld w 0
        2)),
    (decode_SMLAL_ZA_ZZW_2x2 (fld w 17 4) (fld w 13 2) (fld w 6 4) (fld w 4 1) (fld w 3 1) (fld w 0
        2)),
    (decode_SMLSL_ZA_ZZW_2x2 (fld w 17 4) (fld w 13 2) (fld w 6 4) (fld w 4 1) (fld w 3 1) (fld w 0
        2)),
    (decode_UMLAL_ZA_ZZV_2x1 (fld w 16 4) (fld w 13 2) (fld w 5 5) (fld w 4 1) (fld w 3 1) (fld w 0
        2)),
    (decode_UMLSL_ZA_ZZV_2x1 (fld w 16 4) (fld w 13 2) (fld w 5 5) (fld w 4 1) (fld w 3 1) (fld w 0
        2)),
    (decode_SMLAL_ZA_ZZV_2x1 (fld w 16 4) (fld w 13 2) (fld w 5 5) (fld w 4 1) (fld w 3 1) (fld w 0
        2)),
    (decode_SMLSL_ZA_ZZV_2x1 (fld w 16 4) (fld w 13 2) (fld w 5 5) (fld w 4 1) (fld w 3 1) (fld w 0
        2)),
    (decode_UMLAL_ZA_ZZW_4x4 (fld w 18 3) (fld w 13 2) (fld w 7 3) (fld w 4 1) (fld w 3 1) (fld w 0
        2)),
    (decode_UMLSL_ZA_ZZW_4x4 (fld w 18 3) (fld w 13 2) (fld w 7 3) (fld w 4 1) (fld w 3 1) (fld w 0
        2)),
    (decode_SMLAL_ZA_ZZW_4x4 (fld w 18 3) (fld w 13 2) (fld w 7 3) (fld w 4 1) (fld w 3 1) (fld w 0
        2)),
    (decode_SMLSL_ZA_ZZW_4x4 (fld w 18 3) (fld w 13 2) (fld w 7 3) (fld w 4 1) (fld w 3 1) (fld w 0
        2)),
    (decode_UMLAL_ZA_ZZV_4x1 (fld w 16 4) (fld w 13 2) (fld w 5 5) (fld w 4 1) (fld w 3 1) (fld w 0
        2)),
    (decode_UMLSL_ZA_ZZV_4x1 (fld w 16 4) (fld w 13 2) (fld w 5 5) (fld w 4 1) (fld w 3 1) (fld w 0
        2)),
    (decode_SMLAL_ZA_ZZV_4x1 (fld w 16 4) (fld w 13 2) (fld w 5 5) (fld w 4 1) (fld w 3 1) (fld w 0
        2)),
    (decode_SMLSL_ZA_ZZV_4x1 (fld w 16 4) (fld w 13 2) (fld w 5 5) (fld w 4 1) (fld w 3 1) (fld w 0
        2)),
    (decode_UMLAL_ZA_ZZi_1 (fld w 16 4) (fld w 15 1) (fld w 13 2) (fld w 10 2) (fld w 5 5) (fld w 4
        1) (fld w 3 1) (fld w 0 3)),
    (decode_UMLSL_ZA_ZZi_1 (fld w 16 4) (fld w 15 1) (fld w 13 2) (fld w 10 2) (fld w 5 5) (fld w 4
        1) (fld w 3 1) (fld w 0 3)),
    (decode_SMLAL_ZA_ZZi_1 (fld w 16 4) (fld w 15 1) (fld w 13 2) (fld w 10 2) (fld w 5 5) (fld w 4
        1) (fld w 3 1) (fld w 0 3)),
    (decode_SMLSL_ZA_ZZi_1 (fld w 16 4) (fld w 15 1) (fld w 13 2) (fld w 10 2) (fld w 5 5) (fld w 4
        1) (fld w 3 1) (fld w 0 3)),
    (decode_UMLAL_ZA_ZZi_2xi (fld w 16 4) (fld w 13 2) (fld w 10 2) (fld w 6 4) (fld w 4 1) (fld w 3
        1) (fld w 2 1) (fld w 0 2)),
    (decode_UMLSL_ZA_ZZi_2xi (fld w 16 4) (fld w 13 2) (fld w 10 2) (fld w 6 4) (fld w 4 1) (fld w 3
        1) (fld w 2 1) (fld w 0 2)),
    (decode_SMLAL_ZA_ZZi_2xi (fld w 16 4) (fld w 13 2) (fld w 10 2) (fld w 6 4) (fld w 4 1) (fld w 3
        1) (fld w 2 1) (fld w 0 2)),
    (decode_SMLSL_ZA_ZZi_2xi (fld w 16 4) (fld w 13 2) (fld w 10 2) (fld w 6 4) (fld w 4 1) (fld w 3
        1) (fld w 2 1) (fld w 0 2)),
    (decode_UMLAL_ZA_ZZi_4xi (fld w 16 4) (fld w 13 2) (fld w 10 2) (fld w 7 3) (fld w 4 1) (fld w 3
        1) (fld w 2 1) (fld w 0 2)),
    (decode_UMLSL_ZA_ZZi_4xi (fld w 16 4) (fld w 13 2) (fld w 10 2) (fld w 7 3) (fld w 4 1) (fld w 3
        1) (fld w 2 1) (fld w 0 2)),
    (decode_SMLAL_ZA_ZZi_4xi (fld w 16 4) (fld w 13 2) (fld w 10 2) (fld w 7 3) (fld w 4 1) (fld w 3
        1) (fld w 2 1) (fld w 0 2)),
    (decode_SMLSL_ZA_ZZi_4xi (fld w 16 4) (fld w 13 2) (fld w 10 2) (fld w 7 3) (fld w 4 1) (fld w 3
        1) (fld w 2 1) (fld w 0 2)),
    (decode_UMAX_MZ_ZZW_2x2 (fld w 22 2) (fld w 17 4) (fld w 1 4) (fld w 0 1)),
    (decode_SMAX_MZ_ZZW_2x2 (fld w 22 2) (fld w 17 4) (fld w 1 4) (fld w 0 1)),
    (decode_UMAX_MZ_ZZV_2x1 (fld w 22 2) (fld w 16 4) (fld w 1 4) (fld w 0 1)),
    (decode_SMAX_MZ_ZZV_2x1 (fld w 22 2) (fld w 16 4) (fld w 1 4) (fld w 0 1)),
    (decode_UMAX_MZ_ZZW_4x4 (fld w 22 2) (fld w 18 3) (fld w 2 3) (fld w 0 1)),
    (decode_SMAX_MZ_ZZW_4x4 (fld w 22 2) (fld w 18 3) (fld w 2 3) (fld w 0 1))
  ]

noncomputable def entries (pc : Int) (word : BitVec 32) : List Arm :=
  routes.zipWith (fun r a => ⟨r, a⟩) (actions pc word)

theorem entries_routes (pc : Int) (word : BitVec 32) :
    (entries pc word).map Arm.route = routes := by
  rfl

theorem exactSegment (pc : Int) (word : BitVec 32) :
    __DecodeA64_SME__seg12 pc word = runSegment word (entries pc word) := by
  unfold __DecodeA64_SME__seg12 entries routes actions
  simp (config := {decide := true}) only [List.zipWith, runSegment, fld, Guard.test,
    Sail.BitVec.extractLsb, BitVec.extractLsb, Sail.BitVec.castWidth_eq, Nat.reduceSub,
        Nat.reduceAdd,
    singletonSlice, BitVec.extractLsb'_eq_self, Bool.and_assoc, Bool.or_assoc] <;> rfl

end IsaWitness.ModelIface.Decode.Groups.SME.S12
