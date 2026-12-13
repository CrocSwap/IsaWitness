/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.SimdRouting

@[expose] public section

/-! Scratch probe: SME segment 3 as a route table (D776). -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode.SimdRouting
set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.Groups.SME.S03

def routes : List Route :=
  [
    ⟨.both (.slice 16 16 49296#16) (.slice 2 3 0#3), 2304⟩,
    ⟨.both (.slice 16 16 49360#16) (.slice 3 2 0#2), 2305⟩,
    ⟨.both (.slice 16 16 49297#16) (.slice 2 3 0#3), 2306⟩,
    ⟨.both (.slice 16 16 49361#16) (.slice 3 2 0#2), 2307⟩,
    ⟨.slice 8 24 12584960#24, 2308⟩,
    ⟨.both (.slice 16 16 49156#16) (.both (.slice 10 3 0#3) (.slice 3 3 0#3)), 2309⟩,
    ⟨.both (.slice 16 16 49220#16) (.both (.slice 10 3 0#3) (.slice 3 3 0#3)), 2310⟩,
    ⟨.both (.slice 16 16 49284#16) (.both (.slice 10 3 0#3) (.slice 3 3 0#3)), 2311⟩,
    ⟨.both (.slice 16 16 49348#16) (.both (.slice 10 3 0#3) (.slice 3 3 0#3)), 2312⟩,
    ⟨.both (.slice 16 16 49156#16) (.both (.slice 10 3 1#3) (.slice 2 5 0#5)), 2313⟩,
    ⟨.both (.slice 16 16 49220#16) (.both (.slice 10 3 1#3) (.slice 2 5 0#5)), 2314⟩,
    ⟨.both (.slice 16 16 49284#16) (.both (.slice 10 3 1#3) (.slice 2 5 0#5)), 2315⟩,
    ⟨.both (.slice 16 16 49348#16) (.both (.slice 10 3 1#3) (.slice 3 4 0#4)), 2316⟩,
    ⟨.both (.slice 15 17 98312#17) (.both (.slice 10 3 2#3) (.slice 3 3 0#3)), 2317⟩,
    ⟨.both (.slice 15 17 98312#17) (.both (.slice 10 3 3#3) (.slice 3 4 0#4)), 2318⟩,
    ⟨.both (.slice 16 16 49158#16) (.both (.slice 8 5 0#5) (.slice 0 1 0#1)), 2319⟩,
    ⟨.both (.slice 16 16 49222#16) (.both (.slice 8 5 0#5) (.slice 0 1 0#1)), 2320⟩,
    ⟨.both (.slice 16 16 49286#16) (.both (.slice 8 5 0#5) (.slice 0 1 0#1)), 2321⟩,
    ⟨.both (.slice 16 16 49350#16) (.both (.slice 8 5 0#5) (.slice 0 1 0#1)), 2322⟩,
    ⟨.both (.slice 16 16 49158#16) (.both (.slice 7 6 8#6) (.slice 0 2 0#2)), 2323⟩,
    ⟨.both (.slice 16 16 49222#16) (.both (.slice 7 6 8#6) (.slice 0 2 0#2)), 2324⟩,
    ⟨.both (.slice 16 16 49286#16) (.both (.slice 7 6 8#6) (.slice 0 2 0#2)), 2325⟩,
    ⟨.both (.slice 16 16 49350#16) (.both (.slice 8 5 4#5) (.slice 0 2 0#2)), 2326⟩,
    ⟨.both (.slice 15 17 98316#17) (.both (.slice 8 5 8#5) (.slice 0 1 0#1)), 2327⟩,
    ⟨.both (.slice 15 17 98316#17) (.both (.slice 8 5 12#5) (.slice 0 2 0#2)), 2328⟩,
    ⟨.both (.slice 21 11 1288#11) (.both (.slice 13 3 0#3) (.slice 3 1 0#1)), 2329⟩,
    ⟨.both (.slice 21 11 1288#11) (.both (.slice 13 3 1#3) (.slice 3 1 0#1)), 2330⟩,
    ⟨.both (.slice 21 11 1288#11) (.both (.slice 13 3 2#3) (.slice 3 1 0#1)), 2331⟩,
    ⟨.both (.slice 21 11 1288#11) (.both (.slice 13 3 3#3) (.slice 3 1 0#1)), 2332⟩,
    ⟨.both (.slice 21 11 1288#11) (.both (.slice 13 3 4#3) (.slice 2 2 0#2)), 2333⟩,
    ⟨.both (.slice 21 11 1288#11) (.both (.slice 13 3 5#3) (.slice 2 2 0#2)), 2334⟩,
    ⟨.both (.slice 21 11 1288#11) (.both (.slice 13 3 6#3) (.slice 2 2 0#2)), 2335⟩,
    ⟨.both (.slice 21 11 1288#11) (.both (.slice 13 3 7#3) (.slice 2 2 0#2)), 2336⟩,
    ⟨.both (.slice 21 11 1288#11) (.both (.slice 13 3 0#3) (.slice 3 1 1#1)), 2337⟩,
    ⟨.both (.slice 21 11 1288#11) (.both (.slice 13 3 1#3) (.slice 3 1 1#1)), 2338⟩,
    ⟨.both (.slice 21 11 1288#11) (.both (.slice 13 3 2#3) (.slice 3 1 1#1)), 2339⟩,
    ⟨.both (.slice 21 11 1288#11) (.both (.slice 13 3 3#3) (.slice 3 1 1#1)), 2340⟩,
    ⟨.both (.slice 21 11 1288#11) (.both (.slice 13 3 4#3) (.slice 2 2 2#2)), 2341⟩,
    ⟨.both (.slice 21 11 1288#11) (.both (.slice 13 3 5#3) (.slice 2 2 2#2)), 2342⟩
  ]

noncomputable def actions (pc : Int) (w : BitVec 32) : List (SailM Unit) :=
  [
    (decode_ADDHA_ZA_PP_Z_32 (fld w 16 1) (fld w 13 3) (fld w 10 3) (fld w 5 5) (fld w 0 2)),
    (decode_ADDHA_ZA_PP_Z_64 (fld w 16 1) (fld w 13 3) (fld w 10 3) (fld w 5 5) (fld w 0 3)),
    (decode_ADDVA_ZA_PP_Z_32 (fld w 16 1) (fld w 13 3) (fld w 10 3) (fld w 5 5) (fld w 0 2)),
    (decode_ADDVA_ZA_PP_Z_64 (fld w 16 1) (fld w 13 3) (fld w 10 3) (fld w 5 5) (fld w 0 3)),
    (decode_ZERO_ZA_I__ (fld w 0 8)),
    (decode_MOVA_ZA2_Z_B1 (fld w 22 2) (fld w 15 1) (fld w 13 2) (fld w 6 4) (fld w 0 3)),
    (decode_MOVA_ZA2_Z_H1 (fld w 22 2) (fld w 15 1) (fld w 13 2) (fld w 6 4) (fld w 2 1) (fld w 0
        2)),
    (decode_MOVA_ZA2_Z_W1 (fld w 22 2) (fld w 15 1) (fld w 13 2) (fld w 6 4) (fld w 1 2) (fld w 0
        1)),
    (decode_MOVA_ZA2_Z_D1 (fld w 22 2) (fld w 15 1) (fld w 13 2) (fld w 6 4) (fld w 0 3)),
    (decode_MOVA_ZA4_Z_B1 (fld w 22 2) (fld w 15 1) (fld w 13 2) (fld w 7 3) (fld w 0 2)),
    (decode_MOVA_ZA4_Z_H1 (fld w 22 2) (fld w 15 1) (fld w 13 2) (fld w 7 3) (fld w 1 1) (fld w 0
        1)),
    (decode_MOVA_ZA4_Z_W1 (fld w 22 2) (fld w 15 1) (fld w 13 2) (fld w 7 3) (fld w 0 2)),
    (decode_MOVA_ZA4_Z_D1 (fld w 22 2) (fld w 15 1) (fld w 13 2) (fld w 7 3) (fld w 0 3)),
    (decode_MOVA_ZA_MZ2_1 (fld w 13 2) (fld w 6 4) (fld w 0 3)),
    (decode_MOVA_ZA_MZ4_1 (fld w 13 2) (fld w 7 3) (fld w 0 3)),
    (decode_MOVA_MZ2_ZA_B1 (fld w 22 2) (fld w 15 1) (fld w 13 2) (fld w 5 3) (fld w 1 4)),
    (decode_MOVA_MZ2_ZA_H1 (fld w 22 2) (fld w 15 1) (fld w 13 2) (fld w 7 1) (fld w 5 2) (fld w 1
        4)),
    (decode_MOVA_MZ2_ZA_W1 (fld w 22 2) (fld w 15 1) (fld w 13 2) (fld w 6 2) (fld w 5 1) (fld w 1
        4)),
    (decode_MOVA_MZ2_ZA_D1 (fld w 22 2) (fld w 15 1) (fld w 13 2) (fld w 5 3) (fld w 1 4)),
    (decode_MOVA_MZ4_ZA_B1 (fld w 22 2) (fld w 15 1) (fld w 13 2) (fld w 5 2) (fld w 2 3)),
    (decode_MOVA_MZ4_ZA_H1 (fld w 22 2) (fld w 15 1) (fld w 13 2) (fld w 6 1) (fld w 5 1) (fld w 2
        3)),
    (decode_MOVA_MZ4_ZA_W1 (fld w 22 2) (fld w 15 1) (fld w 13 2) (fld w 5 2) (fld w 2 3)),
    (decode_MOVA_MZ4_ZA_D1 (fld w 22 2) (fld w 15 1) (fld w 13 2) (fld w 5 3) (fld w 2 3)),
    (decode_MOVA_MZ_ZA2_1 (fld w 13 2) (fld w 5 3) (fld w 1 4)),
    (decode_MOVA_MZ_ZA4_1 (fld w 13 2) (fld w 5 3) (fld w 2 3)),
    (decode_LD1B_MZx_P_BR_2x8 (fld w 16 5) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld w
        3 1) (fld w 0 3)),
    (decode_LD1H_MZx_P_BR_2x8 (fld w 16 5) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld w
        3 1) (fld w 0 3)),
    (decode_LD1W_MZx_P_BR_2x8 (fld w 16 5) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld w
        3 1) (fld w 0 3)),
    (decode_LD1D_MZx_P_BR_2x8 (fld w 16 5) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld w
        3 1) (fld w 0 3)),
    (decode_LD1B_MZx_P_BR_4x4 (fld w 16 5) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld w
        3 1) (fld w 0 2)),
    (decode_LD1H_MZx_P_BR_4x4 (fld w 16 5) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld w
        3 1) (fld w 0 2)),
    (decode_LD1W_MZx_P_BR_4x4 (fld w 16 5) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld w
        3 1) (fld w 0 2)),
    (decode_LD1D_MZx_P_BR_4x4 (fld w 16 5) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld w
        3 1) (fld w 0 2)),
    (decode_LDNT1B_MZx_P_BR_2x8 (fld w 16 5) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld
        w 3 1) (fld w 0 3)),
    (decode_LDNT1H_MZx_P_BR_2x8 (fld w 16 5) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld
        w 3 1) (fld w 0 3)),
    (decode_LDNT1W_MZx_P_BR_2x8 (fld w 16 5) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld
        w 3 1) (fld w 0 3)),
    (decode_LDNT1D_MZx_P_BR_2x8 (fld w 16 5) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld
        w 3 1) (fld w 0 3)),
    (decode_LDNT1B_MZx_P_BR_4x4 (fld w 16 5) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld
        w 3 1) (fld w 0 2)),
    (decode_LDNT1H_MZx_P_BR_4x4 (fld w 16 5) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld
        w 3 1) (fld w 0 2))
  ]

noncomputable def entries (pc : Int) (word : BitVec 32) : List Arm :=
  routes.zipWith (fun r a => ⟨r, a⟩) (actions pc word)

theorem entries_routes (pc : Int) (word : BitVec 32) :
    (entries pc word).map Arm.route = routes := by
  rfl

theorem exactSegment (pc : Int) (word : BitVec 32) :
    __DecodeA64_SME__seg3 pc word = runSegment word (entries pc word) := by
  unfold __DecodeA64_SME__seg3 entries routes actions
  simp (config := {decide := true}) only [List.zipWith, runSegment, fld, Guard.test,
    Sail.BitVec.extractLsb, BitVec.extractLsb, Sail.BitVec.castWidth_eq, Nat.reduceSub,
        Nat.reduceAdd,
    singletonSlice, BitVec.extractLsb'_eq_self, Bool.and_assoc, Bool.or_assoc] <;> rfl

end IsaWitness.ModelIface.Decode.Groups.SME.S03
