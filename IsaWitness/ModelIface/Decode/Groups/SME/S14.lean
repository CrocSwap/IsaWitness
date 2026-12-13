/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.SimdRouting

@[expose] public section

/-! Scratch probe: SME segment 14 as a route table (D776). -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode.SimdRouting
set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.Groups.SME.S14

def routes : List Route :=
  [
    ⟨.both (.slice 24 8 193#8) (.both (.slice 21 1 1#1) (.both (.slice 10 6 54#6) (.slice 5 2
        2#2))), 2690⟩,
    ⟨.both (.slice 10 22 3164408#22) (.slice 5 1 0#1), 2691⟩,
    ⟨.both (.slice 10 22 3164408#22) (.slice 5 1 1#1), 2692⟩,
    ⟨.both (.slice 10 22 3168504#22) (.slice 5 1 0#1), 2693⟩,
    ⟨.both (.slice 24 8 193#8) (.both (.slice 10 13 3320#13) (.slice 5 2 2#2)), 2694⟩,
    ⟨.both (.slice 24 8 193#8) (.both (.slice 10 13 3320#13) (.slice 5 2 3#2)), 2695⟩,
    ⟨.both (.slice 24 8 193#8) (.both (.slice 10 13 7416#13) (.slice 5 2 2#2)), 2696⟩,
    ⟨.both (.slice 24 8 193#8) (.both (.slice 10 13 3320#13) (.slice 5 2 0#2)), 2697⟩,
    ⟨.both (.slice 24 8 193#8) (.both (.slice 10 13 3320#13) (.slice 5 2 1#2)), 2698⟩,
    ⟨.both (.slice 24 8 193#8) (.both (.slice 10 13 7416#13) (.slice 5 2 0#2)), 2699⟩,
    ⟨.both (.slice 24 8 193#8) (.both (.slice 21 1 1#1) (.both (.slice 10 6 52#6) (.slice 0 1
        0#1))), 2700⟩,
    ⟨.both (.slice 24 8 193#8) (.both (.slice 21 1 1#1) (.both (.slice 10 6 52#6) (.slice 0 1
        1#1))), 2701⟩,
    ⟨.both (.slice 21 11 1545#11) (.both (.slice 10 6 53#6) (.slice 0 1 0#1)), 2702⟩,
    ⟨.both (.slice 21 11 1545#11) (.both (.slice 10 6 53#6) (.slice 0 1 1#1)), 2703⟩,
    ⟨.both (.slice 24 8 193#8) (.both (.slice 10 12 3512#12) (.both (.slice 5 2 0#2) (.slice 0 2
        0#2))), 2704⟩,
    ⟨.both (.slice 24 8 193#8) (.both (.slice 10 12 3512#12) (.both (.slice 5 2 0#2) (.slice 0 2
        2#2))), 2705⟩,
    ⟨.both (.slice 10 22 3165688#22) (.both (.slice 5 2 0#2) (.slice 0 2 0#2)), 2706⟩,
    ⟨.both (.slice 10 22 3165688#22) (.both (.slice 5 2 0#2) (.slice 0 2 2#2)), 2707⟩,
    ⟨.both (.slice 24 8 193#8) (.both (.slice 21 1 1#1) (.both (.slice 13 4 4#4) (.both (.slice 5 1
        0#1) (.slice 0 1 0#1)))), 2708⟩,
    ⟨.both (.slice 24 8 193#8) (.both (.slice 21 1 1#1) (.both (.slice 13 5 12#5) (.both (.slice 5 2
        0#2) (.slice 0 2 0#2)))), 2709⟩,
    ⟨.both (.slice 21 11 1028#11) (.slice 2 3 2#3), 2710⟩,
    ⟨.both (.slice 21 11 1028#11) (.slice 2 3 6#3), 2711⟩,
    ⟨.both (.slice 21 11 1284#11) (.slice 2 3 2#3), 2712⟩,
    ⟨.both (.slice 21 11 1292#11) (.slice 2 3 2#3), 2713⟩,
    ⟨.both (.slice 21 11 1284#11) (.slice 2 3 6#3), 2714⟩,
    ⟨.both (.slice 21 11 1292#11) (.slice 2 3 6#3), 2715⟩,
    ⟨.both (.slice 18 14 12339#14) (.slice 10 2 0#2), 2716⟩,
    ⟨.both (.slice 17 15 24677#15) (.slice 10 2 0#2), 2717⟩,
    ⟨.both (.slice 18 14 12323#14) (.both (.slice 14 1 1#1) (.both (.slice 10 2 0#2) (.slice 0 1
        0#1))), 2718⟩,
    ⟨.both (.slice 17 15 24645#15) (.both (.slice 14 1 1#1) (.both (.slice 10 2 0#2) (.slice 0 1
        0#1))), 2719⟩,
    ⟨.both (.slice 18 14 12323#14) (.both (.slice 14 2 2#2) (.both (.slice 10 2 0#2) (.slice 0 2
        0#2))), 2720⟩,
    ⟨.both (.slice 17 15 24645#15) (.both (.slice 14 2 2#2) (.both (.slice 10 2 0#2) (.slice 0 2
        0#2))), 2721⟩,
    ⟨.both (.slice 10 22 3688416#22) (.slice 0 5 0#5), 2722⟩,
    ⟨.both (.slice 10 22 3690464#22) (.slice 0 5 0#5), 2723⟩,
    ⟨.slice 0 32 3225944065#32, 2724⟩,
    ⟨.both (.slice 15 17 98456#17) (.slice 5 7 31#7), 2725⟩,
    ⟨.both (.slice 15 17 98460#17) (.slice 5 7 31#7), 2726⟩,
    ⟨.both (.slice 15 17 98328#17) (.slice 3 10 0#10), 2730⟩,
    ⟨.both (.slice 15 17 98332#17) (.slice 3 10 0#10), 2731⟩,
    ⟨.both (.slice 15 17 98329#17) (.slice 3 10 0#10), 2732⟩,
    ⟨.both (.slice 15 17 98330#17) (.slice 2 11 0#11), 2733⟩,
    ⟨.both (.slice 15 17 98331#17) (.slice 2 11 0#11), 2734⟩,
    ⟨.both (.slice 15 17 98333#17) (.slice 2 11 0#11), 2735⟩,
    ⟨.both (.slice 15 17 98334#17) (.slice 1 12 0#12), 2736⟩,
    ⟨.both (.slice 15 17 98335#17) (.slice 1 12 0#12), 2737⟩,
    ⟨.both (.slice 18 14 12327#14) (.both (.slice 14 1 1#1) (.both (.slice 10 2 0#2) (.slice 3 1
        0#1))), 2738⟩,
    ⟨.both (.slice 17 15 24653#15) (.both (.slice 14 1 1#1) (.both (.slice 10 2 0#2) (.slice 3 1
        0#1))), 2739⟩
  ]

noncomputable def actions (pc : Int) (w : BitVec 32) : List (SailM Unit) :=
  [
    (decode_SQRSHRU_Z_MZ4__ (fld w 22 2) (fld w 16 5) (fld w 10 1) (fld w 7 3) (fld w 5 1) (fld w 0
        5)),
    (decode_SQCVT_Z_MZ2__ (fld w 6 4) (fld w 5 1) (fld w 0 5)),
    (decode_UQCVT_Z_MZ2__ (fld w 6 4) (fld w 5 1) (fld w 0 5)),
    (decode_SQCVTU_Z_MZ2__ (fld w 6 4) (fld w 5 1) (fld w 0 5)),
    (decode_SQCVTN_Z_MZ4__ (fld w 23 1) (fld w 7 3) (fld w 6 1) (fld w 5 1) (fld w 0 5)),
    (decode_UQCVTN_Z_MZ4__ (fld w 23 1) (fld w 7 3) (fld w 6 1) (fld w 5 1) (fld w 0 5)),
    (decode_SQCVTUN_Z_MZ4__ (fld w 23 1) (fld w 7 3) (fld w 6 1) (fld w 5 1) (fld w 0 5)),
    (decode_SQCVT_Z_MZ4__ (fld w 23 1) (fld w 7 3) (fld w 6 1) (fld w 5 1) (fld w 0 5)),
    (decode_UQCVT_Z_MZ4__ (fld w 23 1) (fld w 7 3) (fld w 6 1) (fld w 5 1) (fld w 0 5)),
    (decode_SQCVTU_Z_MZ4__ (fld w 23 1) (fld w 7 3) (fld w 6 1) (fld w 5 1) (fld w 0 5)),
    (decode_ZIP_MZ_ZZ_2 (fld w 22 2) (fld w 16 5) (fld w 5 5) (fld w 1 4)),
    (decode_UZP_MZ_ZZ_2 (fld w 22 2) (fld w 16 5) (fld w 5 5) (fld w 1 4)),
    (decode_ZIP_MZ_ZZ_2Q (fld w 16 5) (fld w 5 5) (fld w 1 4)),
    (decode_UZP_MZ_ZZ_2Q (fld w 16 5) (fld w 5 5) (fld w 1 4)),
    (decode_ZIP_MZ_Z_4 (fld w 22 2) (fld w 7 3) (fld w 2 3)),
    (decode_UZP_MZ_Z_4 (fld w 22 2) (fld w 7 3) (fld w 2 3)),
    (decode_ZIP_MZ_Z_4Q (fld w 7 3) (fld w 2 3)),
    (decode_UZP_MZ_Z_4Q (fld w 7 3) (fld w 2 3)),
    (decode_SEL_MZ_P_ZZ_2 (fld w 22 2) (fld w 17 4) (fld w 10 3) (fld w 6 4) (fld w 1 4)),
    (decode_SEL_MZ_P_ZZ_4 (fld w 22 2) (fld w 18 3) (fld w 10 3) (fld w 7 3) (fld w 2 3)),
    (decode_BMOPA_ZA_PP_ZZ_32 (fld w 16 5) (fld w 13 3) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld w
        0 2)),
    (decode_BMOPS_ZA_PP_ZZ_32 (fld w 16 5) (fld w 13 3) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld w
        0 2)),
    (decode_SMOPA_ZA32_PP_ZZ_16 (fld w 24 1) (fld w 16 5) (fld w 13 3) (fld w 10 3) (fld w 5 5) (fld
        w 4 1) (fld w 0 2)),
    (decode_UMOPA_ZA32_PP_ZZ_16 (fld w 24 1) (fld w 16 5) (fld w 13 3) (fld w 10 3) (fld w 5 5) (fld
        w 4 1) (fld w 0 2)),
    (decode_SMOPS_ZA32_PP_ZZ_16 (fld w 24 1) (fld w 16 5) (fld w 13 3) (fld w 10 3) (fld w 5 5) (fld
        w 4 1) (fld w 0 2)),
    (decode_UMOPS_ZA32_PP_ZZ_16 (fld w 24 1) (fld w 16 5) (fld w 13 3) (fld w 10 3) (fld w 5 5) (fld
        w 4 1) (fld w 0 2)),
    (decode_LUTI2_Z_ZTZ__ (fld w 14 4) (fld w 12 2) (fld w 5 5) (fld w 0 5)),
    (decode_LUTI4_Z_ZTZ__ (fld w 14 3) (fld w 12 2) (fld w 5 5) (fld w 0 5)),
    (decode_LUTI2_MZ2_ZTZ_1 (fld w 15 3) (fld w 12 2) (fld w 5 5) (fld w 1 4)),
    (decode_LUTI4_MZ2_ZTZ_1 (fld w 15 2) (fld w 12 2) (fld w 5 5) (fld w 1 4)),
    (decode_LUTI2_MZ4_ZTZ_1 (fld w 16 2) (fld w 12 2) (fld w 5 5) (fld w 2 3)),
    (decode_LUTI4_MZ4_ZTZ_1 (fld w 16 1) (fld w 12 2) (fld w 5 5) (fld w 2 3)),
    (decode_LDR_ZT_BR__ (fld w 5 5)),
    (decode_STR_ZT_BR__ (fld w 5 5)),
    (decode_ZERO_ZT_I__ ()),
    (decode_MOVT_R_ZT__ (fld w 12 3) (fld w 0 5)),
    (decode_MOVT_ZT_R__ (fld w 12 3) (fld w 0 5)),
    (decode_ZERO_ZA1_RI_2 (fld w 13 2) (fld w 0 3)),
    (decode_ZERO_ZA1_RI_4 (fld w 13 2) (fld w 0 3)),
    (decode_ZERO_ZA2_RI_1 (fld w 13 2) (fld w 0 3)),
    (decode_ZERO_ZA2_RI_2 (fld w 13 2) (fld w 0 2)),
    (decode_ZERO_ZA2_RI_4 (fld w 13 2) (fld w 0 2)),
    (decode_ZERO_ZA4_RI_1 (fld w 13 2) (fld w 0 2)),
    (decode_ZERO_ZA4_RI_2 (fld w 13 2) (fld w 0 1)),
    (decode_ZERO_ZA4_RI_4 (fld w 13 2) (fld w 0 1)),
    (decode_LUTI2_MZ2_ZTZ_8 (fld w 15 3) (fld w 12 2) (fld w 5 5) (fld w 4 1) (fld w 0 3)),
    (decode_LUTI4_MZ2_ZTZ_8 (fld w 15 2) (fld w 12 2) (fld w 5 5) (fld w 4 1) (fld w 0 3))
  ]

noncomputable def entries (pc : Int) (word : BitVec 32) : List Arm :=
  routes.zipWith (fun r a => ⟨r, a⟩) (actions pc word)

theorem entries_routes (pc : Int) (word : BitVec 32) :
    (entries pc word).map Arm.route = routes := by
  rfl

theorem exactSegment (pc : Int) (word : BitVec 32) :
    __DecodeA64_SME__seg14 pc word = runSegment word (entries pc word) := by
  unfold __DecodeA64_SME__seg14 entries routes actions
  simp (config := {decide := true}) only [List.zipWith, runSegment, fld, Guard.test,
    Sail.BitVec.extractLsb, BitVec.extractLsb, Sail.BitVec.castWidth_eq, Nat.reduceSub,
        Nat.reduceAdd,
    singletonSlice, BitVec.extractLsb'_eq_self, Bool.and_assoc, Bool.or_assoc] <;> rfl

end IsaWitness.ModelIface.Decode.Groups.SME.S14
