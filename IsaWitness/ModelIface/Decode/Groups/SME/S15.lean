/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.SimdRouting

@[expose] public section

/-! Scratch probe: SME segment 15 as a route table (D776). -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode.SimdRouting
set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.Groups.SME.S15

def routes : List Route :=
  [
    ⟨.both (.slice 18 14 12327#14) (.both (.slice 14 2 2#2) (.both (.slice 10 2 0#2) (.slice 2 2
        0#2))), 2740⟩,
    ⟨.both (.slice 17 15 24653#15) (.both (.slice 14 2 2#2) (.both (.slice 10 2 0#2) (.slice 2 2
        0#2))), 2741⟩,
    ⟨.both (.slice 16 16 49154#16) (.slice 9 4 1#4), 2742⟩,
    ⟨.both (.slice 16 16 49218#16) (.slice 9 4 1#4), 2743⟩,
    ⟨.both (.slice 16 16 49282#16) (.slice 9 4 1#4), 2744⟩,
    ⟨.both (.slice 16 16 49346#16) (.slice 9 4 1#4), 2745⟩,
    ⟨.both (.slice 16 16 49347#16) (.slice 9 4 1#4), 2746⟩,
    ⟨.both (.slice 16 16 49158#16) (.both (.slice 8 5 2#5) (.slice 0 1 0#1)), 2747⟩,
    ⟨.both (.slice 16 16 49222#16) (.both (.slice 8 5 2#5) (.slice 0 1 0#1)), 2748⟩,
    ⟨.both (.slice 16 16 49286#16) (.both (.slice 8 5 2#5) (.slice 0 1 0#1)), 2749⟩,
    ⟨.both (.slice 16 16 49350#16) (.both (.slice 8 5 2#5) (.slice 0 1 0#1)), 2750⟩,
    ⟨.both (.slice 16 16 49158#16) (.both (.slice 7 6 12#6) (.slice 0 2 0#2)), 2751⟩,
    ⟨.both (.slice 16 16 49222#16) (.both (.slice 7 6 12#6) (.slice 0 2 0#2)), 2752⟩,
    ⟨.both (.slice 16 16 49286#16) (.both (.slice 7 6 12#6) (.slice 0 2 0#2)), 2753⟩,
    ⟨.both (.slice 16 16 49350#16) (.both (.slice 8 5 6#5) (.slice 0 2 0#2)), 2754⟩,
    ⟨.both (.slice 15 17 98316#17) (.both (.slice 8 5 10#5) (.slice 0 1 0#1)), 2755⟩,
    ⟨.both (.slice 15 17 98316#17) (.both (.slice 8 5 14#5) (.slice 0 2 0#2)), 2756⟩,
    ⟨.both (.slice 21 11 1036#11) (.slice 1 4 4#4), 2757⟩,
    ⟨.both (.slice 21 11 1036#11) (.slice 1 4 12#4), 2758⟩,
    ⟨.both (.slice 21 11 1037#11) (.slice 1 4 4#4), 2759⟩,
    ⟨.both (.slice 21 11 1037#11) (.slice 1 4 12#4), 2760⟩,
    ⟨.both (.slice 15 17 99144#17) (.both (.slice 10 3 7#3) (.slice 3 3 0#3)), 2761⟩,
    ⟨.both (.slice 15 17 99144#17) (.both (.slice 10 3 7#3) (.slice 3 3 1#3)), 2762⟩,
    ⟨.both (.slice 15 17 99272#17) (.both (.slice 10 3 7#3) (.slice 3 3 0#3)), 2763⟩,
    ⟨.both (.slice 15 17 99272#17) (.both (.slice 10 3 7#3) (.slice 3 3 1#3)), 2764⟩,
    ⟨.both (.slice 15 17 99146#17) (.both (.slice 10 3 7#3) (.slice 3 4 0#4)), 2765⟩,
    ⟨.both (.slice 15 17 99146#17) (.both (.slice 10 3 7#3) (.slice 3 4 1#4)), 2766⟩,
    ⟨.both (.slice 15 17 99274#17) (.both (.slice 10 3 7#3) (.slice 3 4 0#4)), 2767⟩,
    ⟨.both (.slice 15 17 99274#17) (.both (.slice 10 3 7#3) (.slice 3 4 1#4)), 2768⟩,
    ⟨.both (.slice 21 11 1549#11) (.both (.slice 15 2 0#2) (.both (.slice 10 3 4#3) (.slice 3 3
        1#3))), 2769⟩,
    ⟨.both (.slice 21 11 1549#11) (.both (.slice 15 2 0#2) (.both (.slice 10 3 4#3) (.slice 3 3
        3#3))), 2770⟩,
    ⟨.both (.slice 21 11 1551#11) (.both (.slice 15 2 0#2) (.both (.slice 10 3 4#3) (.slice 3 3
        1#3))), 2771⟩,
    ⟨.both (.slice 21 11 1551#11) (.both (.slice 15 2 0#2) (.both (.slice 10 3 4#3) (.slice 3 3
        3#3))), 2772⟩,
    ⟨.both (.slice 20 12 3090#12) (.both (.slice 15 1 0#1) (.both (.slice 10 3 7#3) (.slice 3 2
        0#2))), 2773⟩,
    ⟨.both (.slice 20 12 3090#12) (.both (.slice 15 1 0#1) (.both (.slice 10 3 7#3) (.slice 3 2
        1#2))), 2774⟩,
    ⟨.both (.slice 20 12 3094#12) (.both (.slice 15 1 0#1) (.both (.slice 10 3 7#3) (.slice 3 2
        0#2))), 2775⟩,
    ⟨.both (.slice 20 12 3094#12) (.both (.slice 15 1 0#1) (.both (.slice 10 3 7#3) (.slice 3 2
        1#2))), 2776⟩,
    ⟨.both (.slice 21 11 1549#11) (.both (.slice 15 3 2#3) (.both (.slice 10 3 4#3) (.slice 3 4
        1#4))), 2777⟩
  ]

noncomputable def actions {real : Type} [Sail.SailReal real] (pc : Int) (w : BitVec
    32) : List (SailM Unit) :=
  [
    (decode_LUTI2_MZ4_ZTZ_4 (fld w 16 2) (fld w 12 2) (fld w 5 5) (fld w 4 1) (fld w 0 2)),
    (decode_LUTI4_MZ4_ZTZ_4 (fld w 16 1) (fld w 12 2) (fld w 5 5) (fld w 4 1) (fld w 0 2)),
    (decode_MOVAZ_Z_RZA_B (fld w 22 2) (fld w 16 1) (fld w 15 1) (fld w 13 2) (fld w 5 4) (fld w 0
        5)),
    (decode_MOVAZ_Z_RZA_H (fld w 22 2) (fld w 16 1) (fld w 15 1) (fld w 13 2) (fld w 8 1) (fld w 5
        3) (fld w 0 5)),
    (decode_MOVAZ_Z_RZA_W (fld w 22 2) (fld w 16 1) (fld w 15 1) (fld w 13 2) (fld w 7 2) (fld w 5
        2) (fld w 0 5)),
    (decode_MOVAZ_Z_RZA_D (fld w 22 2) (fld w 16 1) (fld w 15 1) (fld w 13 2) (fld w 6 3) (fld w 5
        1) (fld w 0 5)),
    (decode_MOVAZ_Z_RZA_Q (fld w 22 2) (fld w 16 1) (fld w 15 1) (fld w 13 2) (fld w 5 4) (fld w 0
        5)),
    (decode_MOVAZ_MZ2_ZA_B1 (fld w 22 2) (fld w 15 1) (fld w 13 2) (fld w 5 3) (fld w 1 4)),
    (decode_MOVAZ_MZ2_ZA_H1 (fld w 22 2) (fld w 15 1) (fld w 13 2) (fld w 7 1) (fld w 5 2) (fld w 1
        4)),
    (decode_MOVAZ_MZ2_ZA_W1 (fld w 22 2) (fld w 15 1) (fld w 13 2) (fld w 6 2) (fld w 5 1) (fld w 1
        4)),
    (decode_MOVAZ_MZ2_ZA_D1 (fld w 22 2) (fld w 15 1) (fld w 13 2) (fld w 5 3) (fld w 1 4)),
    (decode_MOVAZ_MZ4_ZA_B1 (fld w 22 2) (fld w 15 1) (fld w 13 2) (fld w 5 2) (fld w 2 3)),
    (decode_MOVAZ_MZ4_ZA_H1 (fld w 22 2) (fld w 15 1) (fld w 13 2) (fld w 6 1) (fld w 5 1) (fld w 2
        3)),
    (decode_MOVAZ_MZ4_ZA_W1 (fld w 22 2) (fld w 15 1) (fld w 13 2) (fld w 5 2) (fld w 2 3)),
    (decode_MOVAZ_MZ4_ZA_D1 (fld w 22 2) (fld w 15 1) (fld w 13 2) (fld w 5 3) (fld w 2 3)),
    (decode_MOVAZ_MZ_ZA2_1 (fld w 13 2) (fld w 5 3) (fld w 1 4)),
    (decode_MOVAZ_MZ_ZA4_1 (fld w 13 2) (fld w 5 3) (fld w 2 3)),
    (decode_FMOPA_ZA_PP_ZZ_16 (fld w 16 5) (fld w 13 3) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld w
        0 1)),
    (decode_FMOPS_ZA_PP_ZZ_16 (fld w 16 5) (fld w 13 3) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld w
        0 1)),
    (decode_BFMOPA_ZA_PP_ZZ_16 (fld w 16 5) (fld w 13 3) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld w
        0 1)),
    (decode_BFMOPS_ZA_PP_ZZ_16 (fld w 16 5) (fld w 13 3) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld w
        0 1)),
    (decode_FADD_ZA_ZW_2x2_16 (fld w 22 1) (fld w 13 2) (fld w 6 4) (fld w 3 1) (fld w 0 3)),
    (decode_FSUB_ZA_ZW_2x2_16 (fld w 22 1) (fld w 13 2) (fld w 6 4) (fld w 3 1) (fld w 0 3)),
    (decode_BFADD_ZA_ZW_2x2_16 (fld w 22 1) (fld w 13 2) (fld w 6 4) (fld w 3 1) (fld w 0 3)),
    (decode_BFSUB_ZA_ZW_2x2_16 (fld w 22 1) (fld w 13 2) (fld w 6 4) (fld w 3 1) (fld w 0 3)),
    (decode_FADD_ZA_ZW_4x4_16 (fld w 22 1) (fld w 13 2) (fld w 7 3) (fld w 3 1) (fld w 0 3)),
    (decode_FSUB_ZA_ZW_4x4_16 (fld w 22 1) (fld w 13 2) (fld w 7 3) (fld w 3 1) (fld w 0 3)),
    (decode_BFADD_ZA_ZW_4x4_16 (fld w 22 1) (fld w 13 2) (fld w 7 3) (fld w 3 1) (fld w 0 3)),
    (decode_BFSUB_ZA_ZW_4x4_16 (fld w 22 1) (fld w 13 2) (fld w 7 3) (fld w 3 1) (fld w 0 3)),
    (decode_FMLA_ZA_ZZW_2x2_16 (fld w 22 1) (fld w 17 4) (fld w 13 2) (fld w 6 4) (fld w 4 1) (fld w
        0 3)),
    (decode_FMLS_ZA_ZZW_2x2_16 (fld w 22 1) (fld w 17 4) (fld w 13 2) (fld w 6 4) (fld w 4 1) (fld w
        0 3)),
    (decode_BFMLA_ZA_ZZW_2x2_16 (fld w 22 1) (fld w 17 4) (fld w 13 2) (fld w 6 4) (fld w 4 1) (fld
        w 0 3)),
    (decode_BFMLS_ZA_ZZW_2x2_16 (fld w 22 1) (fld w 17 4) (fld w 13 2) (fld w 6 4) (fld w 4 1) (fld
        w 0 3)),
    (decode_FMLA_ZA_ZZV_2x1_16 (fld w 22 1) (fld w 16 4) (fld w 13 2) (fld w 5 5) (fld w 3 1) (fld w
        0 3)),
    (decode_FMLS_ZA_ZZV_2x1_16 (fld w 22 1) (fld w 16 4) (fld w 13 2) (fld w 5 5) (fld w 3 1) (fld w
        0 3)),
    (decode_BFMLA_ZA_ZZV_2x1_16 (fld w 22 1) (fld w 16 4) (fld w 13 2) (fld w 5 5) (fld w 3 1) (fld
        w 0 3)),
    (decode_BFMLS_ZA_ZZV_2x1_16 (fld w 22 1) (fld w 16 4) (fld w 13 2) (fld w 5 5) (fld w 3 1) (fld
        w 0 3)),
    (decode_FMLA_ZA_ZZW_4x4_16 (fld w 22 1) (fld w 18 3) (fld w 13 2) (fld w 7 3) (fld w 4 1) (fld w
        0 3))
  ]

noncomputable def entries {real : Type} [Sail.SailReal real] (pc : Int) (word : BitVec
    32) : List Arm :=
  routes.zipWith (fun r a => ⟨r, a⟩) (actions (real := real) pc word)

theorem entries_routes {real : Type} [Sail.SailReal real] (pc : Int) (word : BitVec 32) :
    (entries (real := real) pc word).map Arm.route = routes := by
  rfl

theorem exactSegment {real : Type} [Sail.SailReal real] (pc : Int) (word : BitVec 32) :
    __DecodeA64_SME__seg15 (real := real) pc word = runSegment word (entries (real :=
        real) pc word) := by
  unfold __DecodeA64_SME__seg15 entries routes actions
  simp (config := {decide := true}) only [List.zipWith, runSegment, fld, Guard.test,
    Sail.BitVec.extractLsb, BitVec.extractLsb, Sail.BitVec.castWidth_eq, Nat.reduceSub,
        Nat.reduceAdd,
    singletonSlice, BitVec.extractLsb'_eq_self, Bool.and_assoc, Bool.or_assoc] <;> rfl

end IsaWitness.ModelIface.Decode.Groups.SME.S15
