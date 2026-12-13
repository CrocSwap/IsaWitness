/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.SimdRouting

@[expose] public section

/-! Scratch probe: SME segment 8 as a route table (D776). -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode.SimdRouting
set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.Groups.SME.S08

def routes : List Route :=
  [
    ⟨.both (.slice 10 22 3164344#22) (.both (.slice 5 1 0#1) (.slice 0 1 0#1)), 2487⟩,
    ⟨.both (.slice 10 22 3165368#22) (.both (.slice 5 2 0#2) (.slice 0 2 0#2)), 2488⟩,
    ⟨.both (.slice 10 22 3173176#22) (.both (.slice 5 1 0#1) (.slice 0 1 0#1)), 2489⟩,
    ⟨.both (.slice 10 22 3173048#22) (.both (.slice 5 1 0#1) (.slice 0 1 0#1)), 2490⟩,
    ⟨.both (.slice 10 22 3172920#22) (.both (.slice 5 1 0#1) (.slice 0 1 0#1)), 2491⟩,
    ⟨.both (.slice 10 22 3172984#22) (.both (.slice 5 1 0#1) (.slice 0 1 0#1)), 2492⟩,
    ⟨.both (.slice 10 22 3174200#22) (.both (.slice 5 2 0#2) (.slice 0 2 0#2)), 2493⟩,
    ⟨.both (.slice 10 22 3174072#22) (.both (.slice 5 2 0#2) (.slice 0 2 0#2)), 2494⟩,
    ⟨.both (.slice 10 22 3173944#22) (.both (.slice 5 2 0#2) (.slice 0 2 0#2)), 2495⟩,
    ⟨.both (.slice 10 22 3174008#22) (.both (.slice 5 2 0#2) (.slice 0 2 0#2)), 2496⟩,
    ⟨.both (.slice 23 9 387#9) (.both (.slice 15 7 64#7) (.both (.slice 10 3 7#3) (.slice 3 3
        2#3))), 2497⟩,
    ⟨.both (.slice 23 9 387#9) (.both (.slice 15 7 64#7) (.both (.slice 10 3 7#3) (.slice 3 3
        3#3))), 2498⟩,
    ⟨.both (.slice 23 9 387#9) (.both (.slice 15 7 66#7) (.both (.slice 10 3 7#3) (.slice 3 4
        2#4))), 2499⟩,
    ⟨.both (.slice 23 9 387#9) (.both (.slice 15 7 66#7) (.both (.slice 10 3 7#3) (.slice 3 4
        3#4))), 2500⟩,
    ⟨.both (.slice 23 9 387#9) (.both (.slice 21 1 1#1) (.both (.slice 15 2 0#2) (.both (.slice 10 3
        6#3) (.slice 3 3 2#3)))), 2501⟩,
    ⟨.both (.slice 23 9 387#9) (.both (.slice 21 1 1#1) (.both (.slice 15 2 0#2) (.both (.slice 10 3
        6#3) (.slice 3 3 3#3)))), 2502⟩,
    ⟨.both (.slice 23 9 386#9) (.both (.slice 20 2 2#2) (.both (.slice 15 1 0#1) (.both (.slice 10 3
        6#3) (.slice 3 2 2#2)))), 2503⟩,
    ⟨.both (.slice 23 9 386#9) (.both (.slice 20 2 2#2) (.both (.slice 15 1 0#1) (.both (.slice 10 3
        6#3) (.slice 3 2 3#2)))), 2504⟩,
    ⟨.both (.slice 23 9 387#9) (.both (.slice 21 1 1#1) (.both (.slice 15 3 2#3) (.both (.slice 10 3
        6#3) (.slice 3 4 2#4)))), 2505⟩,
    ⟨.both (.slice 23 9 387#9) (.both (.slice 21 1 1#1) (.both (.slice 15 3 2#3) (.both (.slice 10 3
        6#3) (.slice 3 4 3#4)))), 2506⟩,
    ⟨.both (.slice 23 9 386#9) (.both (.slice 20 2 3#2) (.both (.slice 15 1 0#1) (.both (.slice 10 3
        6#3) (.slice 3 2 2#2)))), 2507⟩,
    ⟨.both (.slice 23 9 386#9) (.both (.slice 20 2 3#2) (.both (.slice 15 1 0#1) (.both (.slice 10 3
        6#3) (.slice 3 2 3#2)))), 2508⟩,
    ⟨.both (.slice 23 9 387#9) (.both (.slice 21 1 1#1) (.both (.slice 15 2 0#2) (.both (.slice 10 3
        5#3) (.slice 3 3 2#3)))), 2509⟩,
    ⟨.both (.slice 23 9 387#9) (.both (.slice 21 1 1#1) (.both (.slice 15 2 0#2) (.both (.slice 10 3
        5#3) (.slice 3 3 0#3)))), 2510⟩,
    ⟨.both (.slice 21 11 1549#11) (.both (.slice 15 2 0#2) (.both (.slice 10 3 5#3) (.slice 3 3
        1#3))), 2511⟩,
    ⟨.both (.slice 23 9 386#9) (.both (.slice 20 2 2#2) (.both (.slice 15 1 0#1) (.both (.slice 10 3
        5#3) (.slice 3 2 2#2)))), 2512⟩,
    ⟨.both (.slice 23 9 386#9) (.both (.slice 20 2 2#2) (.both (.slice 15 1 0#1) (.both (.slice 10 3
        5#3) (.slice 3 2 0#2)))), 2513⟩,
    ⟨.both (.slice 20 12 3090#12) (.both (.slice 15 1 0#1) (.both (.slice 10 3 5#3) (.slice 3 2
        1#2))), 2514⟩,
    ⟨.both (.slice 20 12 3090#12) (.both (.slice 15 1 0#1) (.both (.slice 10 3 5#3) (.slice 3 2
        3#2))), 2515⟩,
    ⟨.both (.slice 23 9 387#9) (.both (.slice 21 1 1#1) (.both (.slice 15 3 2#3) (.both (.slice 10 3
        5#3) (.slice 3 4 2#4)))), 2516⟩,
    ⟨.both (.slice 23 9 387#9) (.both (.slice 21 1 1#1) (.both (.slice 15 3 2#3) (.both (.slice 10 3
        5#3) (.slice 3 4 0#4)))), 2517⟩,
    ⟨.both (.slice 21 11 1549#11) (.both (.slice 15 3 2#3) (.both (.slice 10 3 5#3) (.slice 3 4
        1#4))), 2518⟩,
    ⟨.both (.slice 23 9 386#9) (.both (.slice 20 2 3#2) (.both (.slice 15 1 0#1) (.both (.slice 10 3
        5#3) (.slice 3 2 2#2)))), 2519⟩,
    ⟨.both (.slice 23 9 386#9) (.both (.slice 20 2 3#2) (.both (.slice 15 1 0#1) (.both (.slice 10 3
        5#3) (.slice 3 2 0#2)))), 2520⟩,
    ⟨.both (.slice 20 12 3091#12) (.both (.slice 15 1 0#1) (.both (.slice 10 3 5#3) (.slice 3 2
        1#2))), 2521⟩,
    ⟨.both (.slice 20 12 3091#12) (.both (.slice 15 1 0#1) (.both (.slice 10 3 5#3) (.slice 3 2
        3#2))), 2522⟩
  ]

noncomputable def actions {real : Type} [Sail.SailReal real] (pc : Int) (w : BitVec
    32) : List (SailM Unit) :=
  [
    (decode_SCVTF_MZ_Z_2 (fld w 6 4) (fld w 5 1) (fld w 1 4)),
    (decode_SCVTF_MZ_Z_4 (fld w 7 3) (fld w 5 1) (fld w 2 3)),
    (decode_FRINTA_MZ_Z_2 (fld w 22 2) (fld w 6 4) (fld w 1 4)),
    (decode_FRINTM_MZ_Z_2 (fld w 22 2) (fld w 6 4) (fld w 1 4)),
    (decode_FRINTN_MZ_Z_2 (fld w 22 2) (fld w 6 4) (fld w 1 4)),
    (decode_FRINTP_MZ_Z_2 (fld w 22 2) (fld w 6 4) (fld w 1 4)),
    (decode_FRINTA_MZ_Z_4 (fld w 22 2) (fld w 7 3) (fld w 2 3)),
    (decode_FRINTM_MZ_Z_4 (fld w 22 2) (fld w 7 3) (fld w 2 3)),
    (decode_FRINTN_MZ_Z_4 (fld w 22 2) (fld w 7 3) (fld w 2 3)),
    (decode_FRINTP_MZ_Z_4 (fld w 22 2) (fld w 7 3) (fld w 2 3)),
    (decode_ADD_ZA_ZW_2x2 (fld w 22 1) (fld w 13 2) (fld w 6 4) (fld w 3 1) (fld w 0 3)),
    (decode_SUB_ZA_ZW_2x2 (fld w 22 1) (fld w 13 2) (fld w 6 4) (fld w 3 1) (fld w 0 3)),
    (decode_ADD_ZA_ZW_4x4 (fld w 22 1) (fld w 13 2) (fld w 7 3) (fld w 3 1) (fld w 0 3)),
    (decode_SUB_ZA_ZW_4x4 (fld w 22 1) (fld w 13 2) (fld w 7 3) (fld w 3 1) (fld w 0 3)),
    (decode_ADD_ZA_ZZW_2x2 (fld w 22 1) (fld w 17 4) (fld w 13 2) (fld w 6 4) (fld w 3 1) (fld w 0
        3)),
    (decode_SUB_ZA_ZZW_2x2 (fld w 22 1) (fld w 17 4) (fld w 13 2) (fld w 6 4) (fld w 3 1) (fld w 0
        3)),
    (decode_ADD_ZA_ZZV_2x1 (fld w 22 1) (fld w 16 4) (fld w 13 2) (fld w 5 5) (fld w 3 1) (fld w 0
        3)),
    (decode_SUB_ZA_ZZV_2x1 (fld w 22 1) (fld w 16 4) (fld w 13 2) (fld w 5 5) (fld w 3 1) (fld w 0
        3)),
    (decode_ADD_ZA_ZZW_4x4 (fld w 22 1) (fld w 18 3) (fld w 13 2) (fld w 7 3) (fld w 3 1) (fld w 0
        3)),
    (decode_SUB_ZA_ZZW_4x4 (fld w 22 1) (fld w 18 3) (fld w 13 2) (fld w 7 3) (fld w 3 1) (fld w 0
        3)),
    (decode_ADD_ZA_ZZV_4x1 (fld w 22 1) (fld w 16 4) (fld w 13 2) (fld w 5 5) (fld w 3 1) (fld w 0
        3)),
    (decode_SUB_ZA_ZZV_4x1 (fld w 22 1) (fld w 16 4) (fld w 13 2) (fld w 5 5) (fld w 3 1) (fld w 0
        3)),
    (decode_UDOT_ZA_ZZW_2x2 (fld w 22 1) (fld w 17 4) (fld w 13 2) (fld w 6 4) (fld w 4 1) (fld w 0
        3)),
    (decode_SDOT_ZA_ZZW_2x2 (fld w 22 1) (fld w 17 4) (fld w 13 2) (fld w 6 4) (fld w 4 1) (fld w 0
        3)),
    (decode_USDOT_ZA_ZZW_S2x2 (fld w 17 4) (fld w 13 2) (fld w 6 4) (fld w 0 3)),
    (decode_UDOT_ZA_ZZV_2x1 (fld w 22 1) (fld w 16 4) (fld w 13 2) (fld w 5 5) (fld w 4 1) (fld w 0
        3)),
    (decode_SDOT_ZA_ZZV_2x1 (fld w 22 1) (fld w 16 4) (fld w 13 2) (fld w 5 5) (fld w 4 1) (fld w 0
        3)),
    (decode_USDOT_ZA_ZZV_S2x1 (fld w 16 4) (fld w 13 2) (fld w 5 5) (fld w 4 1) (fld w 0 3)),
    (decode_SUDOT_ZA_ZZV_S2x1 (fld w 16 4) (fld w 13 2) (fld w 5 5) (fld w 4 1) (fld w 0 3)),
    (decode_UDOT_ZA_ZZW_4x4 (fld w 22 1) (fld w 18 3) (fld w 13 2) (fld w 7 3) (fld w 4 1) (fld w 0
        3)),
    (decode_SDOT_ZA_ZZW_4x4 (fld w 22 1) (fld w 18 3) (fld w 13 2) (fld w 7 3) (fld w 4 1) (fld w 0
        3)),
    (decode_USDOT_ZA_ZZW_S4x4 (fld w 18 3) (fld w 13 2) (fld w 7 3) (fld w 0 3)),
    (decode_UDOT_ZA_ZZV_4x1 (fld w 22 1) (fld w 16 4) (fld w 13 2) (fld w 5 5) (fld w 4 1) (fld w 0
        3)),
    (decode_SDOT_ZA_ZZV_4x1 (fld w 22 1) (fld w 16 4) (fld w 13 2) (fld w 5 5) (fld w 4 1) (fld w 0
        3)),
    (decode_USDOT_ZA_ZZV_S4x1 (fld w 16 4) (fld w 13 2) (fld w 5 5) (fld w 4 1) (fld w 0 3)),
    (decode_SUDOT_ZA_ZZV_S4x1 (fld w 16 4) (fld w 13 2) (fld w 5 5) (fld w 4 1) (fld w 0 3))
  ]

noncomputable def entries {real : Type} [Sail.SailReal real] (pc : Int) (word : BitVec
    32) : List Arm :=
  routes.zipWith (fun r a => ⟨r, a⟩) (actions (real := real) pc word)

theorem entries_routes {real : Type} [Sail.SailReal real] (pc : Int) (word : BitVec 32) :
    (entries (real := real) pc word).map Arm.route = routes := by
  rfl

theorem exactSegment {real : Type} [Sail.SailReal real] (pc : Int) (word : BitVec 32) :
    __DecodeA64_SME__seg8 (real := real) pc word = runSegment word (entries (real :=
        real) pc word) := by
  unfold __DecodeA64_SME__seg8 entries routes actions
  simp (config := {decide := true}) only [List.zipWith, runSegment, fld, Guard.test,
    Sail.BitVec.extractLsb, BitVec.extractLsb, Sail.BitVec.castWidth_eq, Nat.reduceSub,
        Nat.reduceAdd,
    singletonSlice, BitVec.extractLsb'_eq_self, Bool.and_assoc, Bool.or_assoc] <;> rfl

end IsaWitness.ModelIface.Decode.Groups.SME.S08
