/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.SimdRouting

@[expose] public section

/-! Scratch probe: SME segment 11 as a route table (D776). -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode.SimdRouting
set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.Groups.SME.S11

def routes : List Route :=
  [
    ⟨.both (.slice 20 12 3088#12) (.slice 2 3 5#3), 2587⟩,
    ⟨.both (.slice 20 12 3096#12) (.both (.slice 12 1 0#1) (.slice 2 3 4#3)), 2588⟩,
    ⟨.both (.slice 20 12 3096#12) (.both (.slice 12 1 0#1) (.slice 2 3 6#3)), 2589⟩,
    ⟨.both (.slice 20 12 3096#12) (.both (.slice 12 1 0#1) (.slice 2 3 0#3)), 2590⟩,
    ⟨.both (.slice 20 12 3096#12) (.both (.slice 12 1 0#1) (.slice 2 3 2#3)), 2591⟩,
    ⟨.both (.slice 20 12 3089#12) (.both (.slice 15 1 0#1) (.both (.slice 12 1 0#1) (.slice 3 3
        2#3))), 2592⟩,
    ⟨.both (.slice 20 12 3089#12) (.both (.slice 15 1 0#1) (.both (.slice 12 1 0#1) (.slice 3 3
        3#3))), 2593⟩,
    ⟨.both (.slice 20 12 3089#12) (.both (.slice 15 1 0#1) (.both (.slice 12 1 0#1) (.slice 3 3
        0#3))), 2594⟩,
    ⟨.both (.slice 20 12 3089#12) (.both (.slice 15 1 0#1) (.both (.slice 12 1 0#1) (.slice 3 3
        1#3))), 2595⟩,
    ⟨.both (.slice 20 12 3089#12) (.both (.slice 15 1 0#1) (.both (.slice 12 1 0#1) (.slice 3 3
        4#3))), 2596⟩,
    ⟨.both (.slice 20 12 3089#12) (.both (.slice 15 1 0#1) (.both (.slice 12 1 0#1) (.slice 3 3
        6#3))), 2597⟩,
    ⟨.both (.slice 20 12 3097#12) (.both (.slice 15 1 0#1) (.both (.slice 11 2 0#2) (.slice 3 3
        2#3))), 2598⟩,
    ⟨.both (.slice 20 12 3097#12) (.both (.slice 15 1 0#1) (.both (.slice 11 2 0#2) (.slice 3 3
        3#3))), 2599⟩,
    ⟨.both (.slice 20 12 3097#12) (.both (.slice 15 1 0#1) (.both (.slice 11 2 0#2) (.slice 3 3
        0#3))), 2600⟩,
    ⟨.both (.slice 20 12 3097#12) (.both (.slice 15 1 0#1) (.both (.slice 11 2 0#2) (.slice 3 3
        1#3))), 2601⟩,
    ⟨.both (.slice 20 12 3089#12) (.both (.slice 15 1 1#1) (.both (.slice 12 1 0#1) (.slice 3 4
        2#4))), 2602⟩,
    ⟨.both (.slice 20 12 3089#12) (.both (.slice 15 1 1#1) (.both (.slice 12 1 0#1) (.slice 3 4
        3#4))), 2603⟩,
    ⟨.both (.slice 20 12 3089#12) (.both (.slice 15 1 1#1) (.both (.slice 12 1 0#1) (.slice 3 4
        0#4))), 2604⟩,
    ⟨.both (.slice 20 12 3089#12) (.both (.slice 15 1 1#1) (.both (.slice 12 1 0#1) (.slice 3 4
        1#4))), 2605⟩,
    ⟨.both (.slice 20 12 3089#12) (.both (.slice 15 1 1#1) (.both (.slice 12 1 0#1) (.slice 3 4
        4#4))), 2606⟩,
    ⟨.both (.slice 20 12 3089#12) (.both (.slice 15 1 1#1) (.both (.slice 12 1 0#1) (.slice 3 4
        6#4))), 2607⟩,
    ⟨.both (.slice 20 12 3097#12) (.both (.slice 15 1 1#1) (.both (.slice 11 2 0#2) (.slice 3 4
        2#4))), 2608⟩,
    ⟨.both (.slice 20 12 3097#12) (.both (.slice 15 1 1#1) (.both (.slice 11 2 0#2) (.slice 3 4
        3#4))), 2609⟩,
    ⟨.both (.slice 20 12 3097#12) (.both (.slice 15 1 1#1) (.both (.slice 11 2 0#2) (.slice 3 4
        0#4))), 2610⟩,
    ⟨.both (.slice 20 12 3097#12) (.both (.slice 15 1 1#1) (.both (.slice 11 2 0#2) (.slice 3 4
        1#4))), 2611⟩,
    ⟨.both (.slice 20 12 3094#12) (.both (.slice 15 1 0#1) (.both (.slice 10 3 3#3) (.slice 3 2
        2#2))), 2612⟩,
    ⟨.both (.slice 20 12 3094#12) (.both (.slice 15 1 0#1) (.both (.slice 10 3 3#3) (.slice 3 2
        3#2))), 2613⟩,
    ⟨.both (.slice 20 12 3094#12) (.both (.slice 15 1 0#1) (.both (.slice 10 3 3#3) (.slice 3 2
        0#2))), 2614⟩,
    ⟨.both (.slice 20 12 3094#12) (.both (.slice 15 1 0#1) (.both (.slice 10 3 3#3) (.slice 3 2
        1#2))), 2615⟩,
    ⟨.both (.slice 21 11 1551#11) (.both (.slice 15 2 0#2) (.both (.slice 10 3 2#3) (.slice 2 4
        4#4))), 2616⟩
  ]

noncomputable def actions (pc : Int) (w : BitVec 32) : List (SailM Unit) :=
  [
    (decode_SUMLALL_ZA_ZZi_S (fld w 16 4) (fld w 15 1) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w
        4 1) (fld w 3 1) (fld w 0 2)),
    (decode_UMLALL_ZA_ZZi_D (fld w 16 4) (fld w 15 1) (fld w 13 2) (fld w 10 2) (fld w 5 5) (fld w 4
        1) (fld w 3 1) (fld w 0 2)),
    (decode_UMLSLL_ZA_ZZi_D (fld w 16 4) (fld w 15 1) (fld w 13 2) (fld w 10 2) (fld w 5 5) (fld w 4
        1) (fld w 3 1) (fld w 0 2)),
    (decode_SMLALL_ZA_ZZi_D (fld w 16 4) (fld w 15 1) (fld w 13 2) (fld w 10 2) (fld w 5 5) (fld w 4
        1) (fld w 3 1) (fld w 0 2)),
    (decode_SMLSLL_ZA_ZZi_D (fld w 16 4) (fld w 15 1) (fld w 13 2) (fld w 10 2) (fld w 5 5) (fld w 4
        1) (fld w 3 1) (fld w 0 2)),
    (decode_UMLALL_ZA_ZZi_S2xi (fld w 16 4) (fld w 13 2) (fld w 10 2) (fld w 6 4) (fld w 4 1) (fld w
        3 1) (fld w 1 2) (fld w 0 1)),
    (decode_UMLSLL_ZA_ZZi_S2xi (fld w 16 4) (fld w 13 2) (fld w 10 2) (fld w 6 4) (fld w 4 1) (fld w
        3 1) (fld w 1 2) (fld w 0 1)),
    (decode_SMLALL_ZA_ZZi_S2xi (fld w 16 4) (fld w 13 2) (fld w 10 2) (fld w 6 4) (fld w 4 1) (fld w
        3 1) (fld w 1 2) (fld w 0 1)),
    (decode_SMLSLL_ZA_ZZi_S2xi (fld w 16 4) (fld w 13 2) (fld w 10 2) (fld w 6 4) (fld w 4 1) (fld w
        3 1) (fld w 1 2) (fld w 0 1)),
    (decode_USMLALL_ZA_ZZi_S2xi (fld w 16 4) (fld w 13 2) (fld w 10 2) (fld w 6 4) (fld w 4 1) (fld
        w 3 1) (fld w 1 2) (fld w 0 1)),
    (decode_SUMLALL_ZA_ZZi_S2xi (fld w 16 4) (fld w 13 2) (fld w 10 2) (fld w 6 4) (fld w 4 1) (fld
        w 3 1) (fld w 1 2) (fld w 0 1)),
    (decode_UMLALL_ZA_ZZi_D2xi (fld w 16 4) (fld w 13 2) (fld w 10 1) (fld w 6 4) (fld w 4 1) (fld w
        3 1) (fld w 1 2) (fld w 0 1)),
    (decode_UMLSLL_ZA_ZZi_D2xi (fld w 16 4) (fld w 13 2) (fld w 10 1) (fld w 6 4) (fld w 4 1) (fld w
        3 1) (fld w 1 2) (fld w 0 1)),
    (decode_SMLALL_ZA_ZZi_D2xi (fld w 16 4) (fld w 13 2) (fld w 10 1) (fld w 6 4) (fld w 4 1) (fld w
        3 1) (fld w 1 2) (fld w 0 1)),
    (decode_SMLSLL_ZA_ZZi_D2xi (fld w 16 4) (fld w 13 2) (fld w 10 1) (fld w 6 4) (fld w 4 1) (fld w
        3 1) (fld w 1 2) (fld w 0 1)),
    (decode_UMLALL_ZA_ZZi_S4xi (fld w 16 4) (fld w 13 2) (fld w 10 2) (fld w 7 3) (fld w 4 1) (fld w
        3 1) (fld w 1 2) (fld w 0 1)),
    (decode_UMLSLL_ZA_ZZi_S4xi (fld w 16 4) (fld w 13 2) (fld w 10 2) (fld w 7 3) (fld w 4 1) (fld w
        3 1) (fld w 1 2) (fld w 0 1)),
    (decode_SMLALL_ZA_ZZi_S4xi (fld w 16 4) (fld w 13 2) (fld w 10 2) (fld w 7 3) (fld w 4 1) (fld w
        3 1) (fld w 1 2) (fld w 0 1)),
    (decode_SMLSLL_ZA_ZZi_S4xi (fld w 16 4) (fld w 13 2) (fld w 10 2) (fld w 7 3) (fld w 4 1) (fld w
        3 1) (fld w 1 2) (fld w 0 1)),
    (decode_USMLALL_ZA_ZZi_S4xi (fld w 16 4) (fld w 13 2) (fld w 10 2) (fld w 7 3) (fld w 4 1) (fld
        w 3 1) (fld w 1 2) (fld w 0 1)),
    (decode_SUMLALL_ZA_ZZi_S4xi (fld w 16 4) (fld w 13 2) (fld w 10 2) (fld w 7 3) (fld w 4 1) (fld
        w 3 1) (fld w 1 2) (fld w 0 1)),
    (decode_UMLALL_ZA_ZZi_D4xi (fld w 16 4) (fld w 13 2) (fld w 10 1) (fld w 7 3) (fld w 4 1) (fld w
        3 1) (fld w 1 2) (fld w 0 1)),
    (decode_UMLSLL_ZA_ZZi_D4xi (fld w 16 4) (fld w 13 2) (fld w 10 1) (fld w 7 3) (fld w 4 1) (fld w
        3 1) (fld w 1 2) (fld w 0 1)),
    (decode_SMLALL_ZA_ZZi_D4xi (fld w 16 4) (fld w 13 2) (fld w 10 1) (fld w 7 3) (fld w 4 1) (fld w
        3 1) (fld w 1 2) (fld w 0 1)),
    (decode_SMLSLL_ZA_ZZi_D4xi (fld w 16 4) (fld w 13 2) (fld w 10 1) (fld w 7 3) (fld w 4 1) (fld w
        3 1) (fld w 1 2) (fld w 0 1)),
    (decode_UMLAL_ZA_ZZV_1 (fld w 16 4) (fld w 13 2) (fld w 5 5) (fld w 4 1) (fld w 3 1) (fld w 0
        3)),
    (decode_UMLSL_ZA_ZZV_1 (fld w 16 4) (fld w 13 2) (fld w 5 5) (fld w 4 1) (fld w 3 1) (fld w 0
        3)),
    (decode_SMLAL_ZA_ZZV_1 (fld w 16 4) (fld w 13 2) (fld w 5 5) (fld w 4 1) (fld w 3 1) (fld w 0
        3)),
    (decode_SMLSL_ZA_ZZV_1 (fld w 16 4) (fld w 13 2) (fld w 5 5) (fld w 4 1) (fld w 3 1) (fld w 0
        3)),
    (decode_UMLAL_ZA_ZZW_2x2 (fld w 17 4) (fld w 13 2) (fld w 6 4) (fld w 4 1) (fld w 3 1) (fld w 0
        2))
  ]

noncomputable def entries (pc : Int) (word : BitVec 32) : List Arm :=
  routes.zipWith (fun r a => ⟨r, a⟩) (actions pc word)

theorem entries_routes (pc : Int) (word : BitVec 32) :
    (entries pc word).map Arm.route = routes := by
  rfl

theorem exactSegment (pc : Int) (word : BitVec 32) :
    __DecodeA64_SME__seg11 pc word = runSegment word (entries pc word) := by
  unfold __DecodeA64_SME__seg11 entries routes actions
  simp (config := {decide := true}) only [List.zipWith, runSegment, fld, Guard.test,
    Sail.BitVec.extractLsb, BitVec.extractLsb, Sail.BitVec.castWidth_eq, Nat.reduceSub,
        Nat.reduceAdd,
    singletonSlice, BitVec.extractLsb'_eq_self, Bool.and_assoc, Bool.or_assoc] <;> rfl

end IsaWitness.ModelIface.Decode.Groups.SME.S11
