/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.SimdRouting

@[expose] public section

/-! Scratch probe: SME segment 10 as a route table (D776). -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode.SimdRouting
set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.Groups.SME.S10

def routes : List Route :=
  [
    ⟨.both (.slice 23 9 386#9) (.both (.slice 20 2 2#2) (.both (.slice 15 1 0#1) (.both (.slice 10 3
        1#3) (.slice 2 3 0#3)))), 2557⟩,
    ⟨.both (.slice 23 9 386#9) (.both (.slice 20 2 2#2) (.both (.slice 15 1 0#1) (.both (.slice 10 3
        1#3) (.slice 2 3 2#3)))), 2558⟩,
    ⟨.both (.slice 20 12 3090#12) (.both (.slice 15 1 0#1) (.both (.slice 10 3 1#3) (.slice 2 3
        1#3))), 2559⟩,
    ⟨.both (.slice 23 9 387#9) (.both (.slice 21 1 1#1) (.both (.slice 15 2 0#2) (.both (.slice 10 3
        0#3) (.slice 1 5 8#5)))), 2560⟩,
    ⟨.both (.slice 23 9 387#9) (.both (.slice 21 1 1#1) (.both (.slice 15 2 0#2) (.both (.slice 10 3
        0#3) (.slice 1 5 12#5)))), 2561⟩,
    ⟨.both (.slice 23 9 387#9) (.both (.slice 21 1 1#1) (.both (.slice 15 2 0#2) (.both (.slice 10 3
        0#3) (.slice 1 5 0#5)))), 2562⟩,
    ⟨.both (.slice 23 9 387#9) (.both (.slice 21 1 1#1) (.both (.slice 15 2 0#2) (.both (.slice 10 3
        0#3) (.slice 1 5 4#5)))), 2563⟩,
    ⟨.both (.slice 21 11 1549#11) (.both (.slice 15 2 0#2) (.both (.slice 10 3 0#3) (.slice 1 5
        2#5))), 2564⟩,
    ⟨.both (.slice 23 9 386#9) (.both (.slice 20 2 2#2) (.both (.slice 15 1 0#1) (.both (.slice 10 3
        0#3) (.slice 1 4 8#4)))), 2565⟩,
    ⟨.both (.slice 23 9 386#9) (.both (.slice 20 2 2#2) (.both (.slice 15 1 0#1) (.both (.slice 10 3
        0#3) (.slice 1 4 12#4)))), 2566⟩,
    ⟨.both (.slice 23 9 386#9) (.both (.slice 20 2 2#2) (.both (.slice 15 1 0#1) (.both (.slice 10 3
        0#3) (.slice 1 4 0#4)))), 2567⟩,
    ⟨.both (.slice 23 9 386#9) (.both (.slice 20 2 2#2) (.both (.slice 15 1 0#1) (.both (.slice 10 3
        0#3) (.slice 1 4 4#4)))), 2568⟩,
    ⟨.both (.slice 20 12 3090#12) (.both (.slice 15 1 0#1) (.both (.slice 10 3 0#3) (.slice 1 4
        2#4))), 2569⟩,
    ⟨.both (.slice 20 12 3090#12) (.both (.slice 15 1 0#1) (.both (.slice 10 3 0#3) (.slice 1 4
        10#4))), 2570⟩,
    ⟨.both (.slice 23 9 387#9) (.both (.slice 21 1 1#1) (.both (.slice 15 3 2#3) (.both (.slice 10 3
        0#3) (.slice 1 6 8#6)))), 2571⟩,
    ⟨.both (.slice 23 9 387#9) (.both (.slice 21 1 1#1) (.both (.slice 15 3 2#3) (.both (.slice 10 3
        0#3) (.slice 1 6 12#6)))), 2572⟩,
    ⟨.both (.slice 23 9 387#9) (.both (.slice 21 1 1#1) (.both (.slice 15 3 2#3) (.both (.slice 10 3
        0#3) (.slice 1 6 0#6)))), 2573⟩,
    ⟨.both (.slice 23 9 387#9) (.both (.slice 21 1 1#1) (.both (.slice 15 3 2#3) (.both (.slice 10 3
        0#3) (.slice 1 6 4#6)))), 2574⟩,
    ⟨.both (.slice 21 11 1549#11) (.both (.slice 15 3 2#3) (.both (.slice 10 3 0#3) (.slice 1 6
        2#6))), 2575⟩,
    ⟨.both (.slice 23 9 386#9) (.both (.slice 20 2 3#2) (.both (.slice 15 1 0#1) (.both (.slice 10 3
        0#3) (.slice 1 4 8#4)))), 2576⟩,
    ⟨.both (.slice 23 9 386#9) (.both (.slice 20 2 3#2) (.both (.slice 15 1 0#1) (.both (.slice 10 3
        0#3) (.slice 1 4 12#4)))), 2577⟩,
    ⟨.both (.slice 23 9 386#9) (.both (.slice 20 2 3#2) (.both (.slice 15 1 0#1) (.both (.slice 10 3
        0#3) (.slice 1 4 0#4)))), 2578⟩,
    ⟨.both (.slice 23 9 386#9) (.both (.slice 20 2 3#2) (.both (.slice 15 1 0#1) (.both (.slice 10 3
        0#3) (.slice 1 4 4#4)))), 2579⟩,
    ⟨.both (.slice 20 12 3091#12) (.both (.slice 15 1 0#1) (.both (.slice 10 3 0#3) (.slice 1 4
        2#4))), 2580⟩,
    ⟨.both (.slice 20 12 3091#12) (.both (.slice 15 1 0#1) (.both (.slice 10 3 0#3) (.slice 1 4
        10#4))), 2581⟩,
    ⟨.both (.slice 20 12 3088#12) (.slice 2 3 4#3), 2582⟩,
    ⟨.both (.slice 20 12 3088#12) (.slice 2 3 6#3), 2583⟩,
    ⟨.both (.slice 20 12 3088#12) (.slice 2 3 0#3), 2584⟩,
    ⟨.both (.slice 20 12 3088#12) (.slice 2 3 2#3), 2585⟩,
    ⟨.both (.slice 20 12 3088#12) (.slice 2 3 1#3), 2586⟩
  ]

noncomputable def actions (pc : Int) (w : BitVec 32) : List (SailM Unit) :=
  [
    (decode_SMLALL_ZA_ZZV_1 (fld w 22 1) (fld w 16 4) (fld w 13 2) (fld w 5 5) (fld w 4 1) (fld w 3
        1) (fld w 0 2)),
    (decode_SMLSLL_ZA_ZZV_1 (fld w 22 1) (fld w 16 4) (fld w 13 2) (fld w 5 5) (fld w 4 1) (fld w 3
        1) (fld w 0 2)),
    (decode_USMLALL_ZA_ZZV_S (fld w 22 1) (fld w 16 4) (fld w 13 2) (fld w 5 5) (fld w 4 1) (fld w 3
        1) (fld w 0 2)),
    (decode_UMLALL_ZA_ZZW_2x2 (fld w 22 1) (fld w 17 4) (fld w 13 2) (fld w 6 4) (fld w 4 1) (fld w
        3 1) (fld w 0 1)),
    (decode_UMLSLL_ZA_ZZW_2x2 (fld w 22 1) (fld w 17 4) (fld w 13 2) (fld w 6 4) (fld w 4 1) (fld w
        3 1) (fld w 0 1)),
    (decode_SMLALL_ZA_ZZW_2x2 (fld w 22 1) (fld w 17 4) (fld w 13 2) (fld w 6 4) (fld w 4 1) (fld w
        3 1) (fld w 0 1)),
    (decode_SMLSLL_ZA_ZZW_2x2 (fld w 22 1) (fld w 17 4) (fld w 13 2) (fld w 6 4) (fld w 4 1) (fld w
        3 1) (fld w 0 1)),
    (decode_USMLALL_ZA_ZZW_S2x2 (fld w 22 1) (fld w 17 4) (fld w 13 2) (fld w 6 4) (fld w 4 1) (fld
        w 3 1) (fld w 0 1)),
    (decode_UMLALL_ZA_ZZV_2x1 (fld w 22 1) (fld w 16 4) (fld w 13 2) (fld w 5 5) (fld w 4 1) (fld w
        3 1) (fld w 0 1)),
    (decode_UMLSLL_ZA_ZZV_2x1 (fld w 22 1) (fld w 16 4) (fld w 13 2) (fld w 5 5) (fld w 4 1) (fld w
        3 1) (fld w 0 1)),
    (decode_SMLALL_ZA_ZZV_2x1 (fld w 22 1) (fld w 16 4) (fld w 13 2) (fld w 5 5) (fld w 4 1) (fld w
        3 1) (fld w 0 1)),
    (decode_SMLSLL_ZA_ZZV_2x1 (fld w 22 1) (fld w 16 4) (fld w 13 2) (fld w 5 5) (fld w 4 1) (fld w
        3 1) (fld w 0 1)),
    (decode_USMLALL_ZA_ZZV_S2x1 (fld w 22 1) (fld w 16 4) (fld w 13 2) (fld w 5 5) (fld w 4 1) (fld
        w 3 1) (fld w 0 1)),
    (decode_SUMLALL_ZA_ZZV_S2x1 (fld w 22 1) (fld w 16 4) (fld w 13 2) (fld w 5 5) (fld w 4 1) (fld
        w 3 1) (fld w 0 1)),
    (decode_UMLALL_ZA_ZZW_4x4 (fld w 22 1) (fld w 18 3) (fld w 13 2) (fld w 7 3) (fld w 4 1) (fld w
        3 1) (fld w 0 1)),
    (decode_UMLSLL_ZA_ZZW_4x4 (fld w 22 1) (fld w 18 3) (fld w 13 2) (fld w 7 3) (fld w 4 1) (fld w
        3 1) (fld w 0 1)),
    (decode_SMLALL_ZA_ZZW_4x4 (fld w 22 1) (fld w 18 3) (fld w 13 2) (fld w 7 3) (fld w 4 1) (fld w
        3 1) (fld w 0 1)),
    (decode_SMLSLL_ZA_ZZW_4x4 (fld w 22 1) (fld w 18 3) (fld w 13 2) (fld w 7 3) (fld w 4 1) (fld w
        3 1) (fld w 0 1)),
    (decode_USMLALL_ZA_ZZW_S4x4 (fld w 22 1) (fld w 18 3) (fld w 13 2) (fld w 7 3) (fld w 4 1) (fld
        w 3 1) (fld w 0 1)),
    (decode_UMLALL_ZA_ZZV_4x1 (fld w 22 1) (fld w 16 4) (fld w 13 2) (fld w 5 5) (fld w 4 1) (fld w
        3 1) (fld w 0 1)),
    (decode_UMLSLL_ZA_ZZV_4x1 (fld w 22 1) (fld w 16 4) (fld w 13 2) (fld w 5 5) (fld w 4 1) (fld w
        3 1) (fld w 0 1)),
    (decode_SMLALL_ZA_ZZV_4x1 (fld w 22 1) (fld w 16 4) (fld w 13 2) (fld w 5 5) (fld w 4 1) (fld w
        3 1) (fld w 0 1)),
    (decode_SMLSLL_ZA_ZZV_4x1 (fld w 22 1) (fld w 16 4) (fld w 13 2) (fld w 5 5) (fld w 4 1) (fld w
        3 1) (fld w 0 1)),
    (decode_USMLALL_ZA_ZZV_S4x1 (fld w 22 1) (fld w 16 4) (fld w 13 2) (fld w 5 5) (fld w 4 1) (fld
        w 3 1) (fld w 0 1)),
    (decode_SUMLALL_ZA_ZZV_S4x1 (fld w 22 1) (fld w 16 4) (fld w 13 2) (fld w 5 5) (fld w 4 1) (fld
        w 3 1) (fld w 0 1)),
    (decode_UMLALL_ZA_ZZi_S (fld w 16 4) (fld w 15 1) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 4
        1) (fld w 3 1) (fld w 0 2)),
    (decode_UMLSLL_ZA_ZZi_S (fld w 16 4) (fld w 15 1) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 4
        1) (fld w 3 1) (fld w 0 2)),
    (decode_SMLALL_ZA_ZZi_S (fld w 16 4) (fld w 15 1) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 4
        1) (fld w 3 1) (fld w 0 2)),
    (decode_SMLSLL_ZA_ZZi_S (fld w 16 4) (fld w 15 1) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 4
        1) (fld w 3 1) (fld w 0 2)),
    (decode_USMLALL_ZA_ZZi_S (fld w 16 4) (fld w 15 1) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w
        4 1) (fld w 3 1) (fld w 0 2))
  ]

noncomputable def entries (pc : Int) (word : BitVec 32) : List Arm :=
  routes.zipWith (fun r a => ⟨r, a⟩) (actions pc word)

theorem entries_routes (pc : Int) (word : BitVec 32) :
    (entries pc word).map Arm.route = routes := by
  rfl

theorem exactSegment (pc : Int) (word : BitVec 32) :
    __DecodeA64_SME__seg10 pc word = runSegment word (entries pc word) := by
  unfold __DecodeA64_SME__seg10 entries routes actions
  simp (config := {decide := true}) only [List.zipWith, runSegment, fld, Guard.test,
    Sail.BitVec.extractLsb, BitVec.extractLsb, Sail.BitVec.castWidth_eq, Nat.reduceSub,
        Nat.reduceAdd,
    singletonSlice, BitVec.extractLsb'_eq_self, Bool.and_assoc, Bool.or_assoc] <;> rfl

end IsaWitness.ModelIface.Decode.Groups.SME.S10
