/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.SimdRouting

@[expose] public section

/-! Scratch probe: SME segment 9 as a route table (D776). -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode.SimdRouting
set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.Groups.SME.S09

def routes : List Route :=
  [
    ⟨.both (.slice 20 12 3093#12) (.both (.slice 15 1 0#1) (.both (.slice 12 1 1#1) (.slice 3 3
        6#3))), 2523⟩,
    ⟨.both (.slice 20 12 3093#12) (.both (.slice 15 1 0#1) (.both (.slice 12 1 1#1) (.slice 3 3
        4#3))), 2524⟩,
    ⟨.both (.slice 20 12 3093#12) (.both (.slice 15 1 0#1) (.both (.slice 12 1 1#1) (.slice 3 3
        5#3))), 2525⟩,
    ⟨.both (.slice 20 12 3093#12) (.both (.slice 15 1 0#1) (.both (.slice 12 1 1#1) (.slice 3 3
        7#3))), 2526⟩,
    ⟨.both (.slice 20 12 3101#12) (.both (.slice 15 1 0#1) (.both (.slice 11 2 0#2) (.slice 3 3
        3#3))), 2527⟩,
    ⟨.both (.slice 20 12 3101#12) (.both (.slice 15 1 0#1) (.both (.slice 11 2 0#2) (.slice 3 3
        1#3))), 2528⟩,
    ⟨.both (.slice 20 12 3093#12) (.both (.slice 15 1 1#1) (.both (.slice 12 1 1#1) (.slice 3 4
        6#4))), 2529⟩,
    ⟨.both (.slice 20 12 3093#12) (.both (.slice 15 1 1#1) (.both (.slice 12 1 1#1) (.slice 3 4
        4#4))), 2530⟩,
    ⟨.both (.slice 20 12 3093#12) (.both (.slice 15 1 1#1) (.both (.slice 12 1 1#1) (.slice 3 4
        5#4))), 2531⟩,
    ⟨.both (.slice 20 12 3093#12) (.both (.slice 15 1 1#1) (.both (.slice 12 1 1#1) (.slice 3 4
        7#4))), 2532⟩,
    ⟨.both (.slice 20 12 3101#12) (.both (.slice 15 1 1#1) (.both (.slice 11 2 0#2) (.slice 3 4
        3#4))), 2533⟩,
    ⟨.both (.slice 20 12 3101#12) (.both (.slice 15 1 1#1) (.both (.slice 11 2 0#2) (.slice 3 4
        1#4))), 2534⟩,
    ⟨.both (.slice 20 12 3093#12) (.both (.slice 15 1 1#1) (.both (.slice 12 1 0#1) (.slice 3 4
        6#4))), 2535⟩,
    ⟨.both (.slice 20 12 3093#12) (.both (.slice 15 1 1#1) (.both (.slice 12 1 0#1) (.slice 3 4
        4#4))), 2536⟩,
    ⟨.both (.slice 20 12 3093#12) (.both (.slice 15 1 1#1) (.both (.slice 12 1 0#1) (.slice 3 4
        5#4))), 2537⟩,
    ⟨.both (.slice 20 12 3093#12) (.both (.slice 15 1 1#1) (.both (.slice 12 1 0#1) (.slice 3 4
        7#4))), 2538⟩,
    ⟨.both (.slice 20 12 3101#12) (.both (.slice 15 1 1#1) (.both (.slice 11 2 1#2) (.slice 3 4
        3#4))), 2539⟩,
    ⟨.both (.slice 20 12 3101#12) (.both (.slice 15 1 1#1) (.both (.slice 11 2 1#2) (.slice 3 4
        1#4))), 2540⟩,
    ⟨.both (.slice 21 11 1551#11) (.both (.slice 15 2 0#2) (.both (.slice 10 3 5#3) (.slice 3 3
        3#3))), 2541⟩,
    ⟨.both (.slice 21 11 1551#11) (.both (.slice 15 2 0#2) (.both (.slice 10 3 5#3) (.slice 3 3
        1#3))), 2542⟩,
    ⟨.both (.slice 20 12 3094#12) (.both (.slice 15 1 0#1) (.both (.slice 10 3 5#3) (.slice 3 2
        3#2))), 2543⟩,
    ⟨.both (.slice 20 12 3094#12) (.both (.slice 15 1 0#1) (.both (.slice 10 3 5#3) (.slice 3 2
        1#2))), 2544⟩,
    ⟨.both (.slice 21 11 1551#11) (.both (.slice 15 3 2#3) (.both (.slice 10 3 5#3) (.slice 3 4
        3#4))), 2545⟩,
    ⟨.both (.slice 21 11 1551#11) (.both (.slice 15 3 2#3) (.both (.slice 10 3 5#3) (.slice 3 4
        1#4))), 2546⟩,
    ⟨.both (.slice 20 12 3095#12) (.both (.slice 15 1 0#1) (.both (.slice 10 3 5#3) (.slice 3 2
        3#2))), 2547⟩,
    ⟨.both (.slice 20 12 3095#12) (.both (.slice 15 1 0#1) (.both (.slice 10 3 5#3) (.slice 3 2
        1#2))), 2548⟩,
    ⟨.both (.slice 20 12 3093#12) (.both (.slice 15 1 0#1) (.both (.slice 12 1 1#1) (.slice 3 3
        2#3))), 2549⟩,
    ⟨.both (.slice 20 12 3093#12) (.both (.slice 15 1 0#1) (.both (.slice 12 1 1#1) (.slice 3 3
        0#3))), 2550⟩,
    ⟨.both (.slice 20 12 3093#12) (.both (.slice 15 1 1#1) (.both (.slice 12 1 1#1) (.slice 3 4
        2#4))), 2551⟩,
    ⟨.both (.slice 20 12 3093#12) (.both (.slice 15 1 1#1) (.both (.slice 12 1 1#1) (.slice 3 4
        0#4))), 2552⟩,
    ⟨.both (.slice 20 12 3093#12) (.both (.slice 15 1 0#1) (.both (.slice 12 1 0#1) (.slice 3 3
        6#3))), 2553⟩,
    ⟨.both (.slice 20 12 3093#12) (.both (.slice 15 1 0#1) (.both (.slice 12 1 0#1) (.slice 3 3
        4#3))), 2554⟩,
    ⟨.both (.slice 23 9 386#9) (.both (.slice 20 2 2#2) (.both (.slice 15 1 0#1) (.both (.slice 10 3
        1#3) (.slice 2 3 4#3)))), 2555⟩,
    ⟨.both (.slice 23 9 386#9) (.both (.slice 20 2 2#2) (.both (.slice 15 1 0#1) (.both (.slice 10 3
        1#3) (.slice 2 3 6#3)))), 2556⟩
  ]

noncomputable def actions (pc : Int) (w : BitVec 32) : List (SailM Unit) :=
  [
    (decode_UDOT_ZA_ZZi_S2xi (fld w 16 4) (fld w 13 2) (fld w 10 2) (fld w 6 4) (fld w 4 1) (fld w 0
        3)),
    (decode_SDOT_ZA_ZZi_S2xi (fld w 16 4) (fld w 13 2) (fld w 10 2) (fld w 6 4) (fld w 4 1) (fld w 0
        3)),
    (decode_USDOT_ZA_ZZi_S2xi (fld w 16 4) (fld w 13 2) (fld w 10 2) (fld w 6 4) (fld w 4 1) (fld w
        0 3)),
    (decode_SUDOT_ZA_ZZi_S2xi (fld w 16 4) (fld w 13 2) (fld w 10 2) (fld w 6 4) (fld w 4 1) (fld w
        0 3)),
    (decode_UDOT_ZA_ZZi_D2xi (fld w 16 4) (fld w 13 2) (fld w 10 1) (fld w 6 4) (fld w 4 1) (fld w 0
        3)),
    (decode_SDOT_ZA_ZZi_D2xi (fld w 16 4) (fld w 13 2) (fld w 10 1) (fld w 6 4) (fld w 4 1) (fld w 0
        3)),
    (decode_UDOT_ZA_ZZi_S4xi (fld w 16 4) (fld w 13 2) (fld w 10 2) (fld w 7 3) (fld w 4 1) (fld w 0
        3)),
    (decode_SDOT_ZA_ZZi_S4xi (fld w 16 4) (fld w 13 2) (fld w 10 2) (fld w 7 3) (fld w 4 1) (fld w 0
        3)),
    (decode_USDOT_ZA_ZZi_S4xi (fld w 16 4) (fld w 13 2) (fld w 10 2) (fld w 7 3) (fld w 4 1) (fld w
        0 3)),
    (decode_SUDOT_ZA_ZZi_S4xi (fld w 16 4) (fld w 13 2) (fld w 10 2) (fld w 7 3) (fld w 4 1) (fld w
        0 3)),
    (decode_UDOT_ZA_ZZi_D4xi (fld w 16 4) (fld w 13 2) (fld w 10 1) (fld w 7 3) (fld w 4 1) (fld w 0
        3)),
    (decode_SDOT_ZA_ZZi_D4xi (fld w 16 4) (fld w 13 2) (fld w 10 1) (fld w 7 3) (fld w 4 1) (fld w 0
        3)),
    (decode_UVDOT_ZA_ZZi_S4xi (fld w 16 4) (fld w 13 2) (fld w 10 2) (fld w 7 3) (fld w 4 1) (fld w
        0 3)),
    (decode_SVDOT_ZA_ZZi_S4xi (fld w 16 4) (fld w 13 2) (fld w 10 2) (fld w 7 3) (fld w 4 1) (fld w
        0 3)),
    (decode_USVDOT_ZA_ZZi_S4xi (fld w 16 4) (fld w 13 2) (fld w 10 2) (fld w 7 3) (fld w 4 1) (fld w
        0 3)),
    (decode_SUVDOT_ZA_ZZi_S4xi (fld w 16 4) (fld w 13 2) (fld w 10 2) (fld w 7 3) (fld w 4 1) (fld w
        0 3)),
    (decode_UVDOT_ZA_ZZi_D4xi (fld w 16 4) (fld w 13 2) (fld w 10 1) (fld w 7 3) (fld w 4 1) (fld w
        0 3)),
    (decode_SVDOT_ZA_ZZi_D4xi (fld w 16 4) (fld w 13 2) (fld w 10 1) (fld w 7 3) (fld w 4 1) (fld w
        0 3)),
    (decode_UDOT_ZA32_ZZW_2x2 (fld w 17 4) (fld w 13 2) (fld w 6 4) (fld w 4 1) (fld w 0 3)),
    (decode_SDOT_ZA32_ZZW_2x2 (fld w 17 4) (fld w 13 2) (fld w 6 4) (fld w 4 1) (fld w 0 3)),
    (decode_UDOT_ZA32_ZZV_2x1 (fld w 16 4) (fld w 13 2) (fld w 5 5) (fld w 4 1) (fld w 0 3)),
    (decode_SDOT_ZA32_ZZV_2x1 (fld w 16 4) (fld w 13 2) (fld w 5 5) (fld w 4 1) (fld w 0 3)),
    (decode_UDOT_ZA32_ZZW_4x4 (fld w 18 3) (fld w 13 2) (fld w 7 3) (fld w 4 1) (fld w 0 3)),
    (decode_SDOT_ZA32_ZZW_4x4 (fld w 18 3) (fld w 13 2) (fld w 7 3) (fld w 4 1) (fld w 0 3)),
    (decode_UDOT_ZA32_ZZV_4x1 (fld w 16 4) (fld w 13 2) (fld w 5 5) (fld w 4 1) (fld w 0 3)),
    (decode_SDOT_ZA32_ZZV_4x1 (fld w 16 4) (fld w 13 2) (fld w 5 5) (fld w 4 1) (fld w 0 3)),
    (decode_UDOT_ZA32_ZZi_2xi (fld w 16 4) (fld w 13 2) (fld w 10 2) (fld w 6 4) (fld w 4 1) (fld w
        0 3)),
    (decode_SDOT_ZA32_ZZi_2xi (fld w 16 4) (fld w 13 2) (fld w 10 2) (fld w 6 4) (fld w 4 1) (fld w
        0 3)),
    (decode_UDOT_ZA32_ZZi_4xi (fld w 16 4) (fld w 13 2) (fld w 10 2) (fld w 7 3) (fld w 4 1) (fld w
        0 3)),
    (decode_SDOT_ZA32_ZZi_4xi (fld w 16 4) (fld w 13 2) (fld w 10 2) (fld w 7 3) (fld w 4 1) (fld w
        0 3)),
    (decode_UVDOT_ZA32_ZZi_2xi (fld w 16 4) (fld w 13 2) (fld w 10 2) (fld w 6 4) (fld w 4 1) (fld w
        0 3)),
    (decode_SVDOT_ZA32_ZZi_2xi (fld w 16 4) (fld w 13 2) (fld w 10 2) (fld w 6 4) (fld w 4 1) (fld w
        0 3)),
    (decode_UMLALL_ZA_ZZV_1 (fld w 22 1) (fld w 16 4) (fld w 13 2) (fld w 5 5) (fld w 4 1) (fld w 3
        1) (fld w 0 2)),
    (decode_UMLSLL_ZA_ZZV_1 (fld w 22 1) (fld w 16 4) (fld w 13 2) (fld w 5 5) (fld w 4 1) (fld w 3
        1) (fld w 0 2))
  ]

noncomputable def entries (pc : Int) (word : BitVec 32) : List Arm :=
  routes.zipWith (fun r a => ⟨r, a⟩) (actions pc word)

theorem entries_routes (pc : Int) (word : BitVec 32) :
    (entries pc word).map Arm.route = routes := by
  rfl

theorem exactSegment (pc : Int) (word : BitVec 32) :
    __DecodeA64_SME__seg9 pc word = runSegment word (entries pc word) := by
  unfold __DecodeA64_SME__seg9 entries routes actions
  simp (config := {decide := true}) only [List.zipWith, runSegment, fld, Guard.test,
    Sail.BitVec.extractLsb, BitVec.extractLsb, Sail.BitVec.castWidth_eq, Nat.reduceSub,
        Nat.reduceAdd,
    singletonSlice, BitVec.extractLsb'_eq_self, Bool.and_assoc, Bool.or_assoc] <;> rfl

end IsaWitness.ModelIface.Decode.Groups.SME.S09
