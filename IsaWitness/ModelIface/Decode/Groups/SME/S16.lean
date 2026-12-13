/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.SimdRouting

@[expose] public section

/-! Scratch probe: SME segment 16 as a route table (D776). -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode.SimdRouting
set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.Groups.SME.S16

def routes : List Route :=
  [
    ⟨.both (.slice 21 11 1549#11) (.both (.slice 15 3 2#3) (.both (.slice 10 3 4#3) (.slice 3 4
        3#4))), 2778⟩,
    ⟨.both (.slice 21 11 1551#11) (.both (.slice 15 3 2#3) (.both (.slice 10 3 4#3) (.slice 3 4
        1#4))), 2779⟩,
    ⟨.both (.slice 21 11 1551#11) (.both (.slice 15 3 2#3) (.both (.slice 10 3 4#3) (.slice 3 4
        3#4))), 2780⟩,
    ⟨.both (.slice 20 12 3091#12) (.both (.slice 15 1 0#1) (.both (.slice 10 3 7#3) (.slice 3 2
        0#2))), 2781⟩,
    ⟨.both (.slice 20 12 3091#12) (.both (.slice 15 1 0#1) (.both (.slice 10 3 7#3) (.slice 3 2
        1#2))), 2782⟩,
    ⟨.both (.slice 20 12 3095#12) (.both (.slice 15 1 0#1) (.both (.slice 10 3 7#3) (.slice 3 2
        0#2))), 2783⟩,
    ⟨.both (.slice 20 12 3095#12) (.both (.slice 15 1 0#1) (.both (.slice 10 3 7#3) (.slice 3 2
        1#2))), 2784⟩,
    ⟨.both (.slice 20 12 3089#12) (.both (.slice 15 1 0#1) (.both (.slice 12 1 1#1) (.slice 4 2
        0#2))), 2785⟩,
    ⟨.both (.slice 20 12 3089#12) (.both (.slice 15 1 0#1) (.both (.slice 12 1 1#1) (.slice 4 2
        1#2))), 2786⟩,
    ⟨.both (.slice 20 12 3089#12) (.both (.slice 15 1 0#1) (.both (.slice 12 1 1#1) (.slice 4 2
        2#2))), 2787⟩,
    ⟨.both (.slice 20 12 3089#12) (.both (.slice 15 1 0#1) (.both (.slice 12 1 1#1) (.slice 4 2
        3#2))), 2788⟩,
    ⟨.both (.slice 20 12 3089#12) (.both (.slice 15 1 1#1) (.both (.slice 12 1 1#1) (.slice 4 3
        0#3))), 2789⟩,
    ⟨.both (.slice 20 12 3089#12) (.both (.slice 15 1 1#1) (.both (.slice 12 1 1#1) (.slice 4 3
        1#3))), 2790⟩,
    ⟨.both (.slice 20 12 3089#12) (.both (.slice 15 1 1#1) (.both (.slice 12 1 1#1) (.slice 4 3
        2#3))), 2791⟩,
    ⟨.both (.slice 20 12 3089#12) (.both (.slice 15 1 1#1) (.both (.slice 12 1 1#1) (.slice 4 3
        3#3))), 2792⟩,
    ⟨.both (.slice 21 11 1545#11) (.both (.slice 5 12 1416#12) (.slice 0 1 0#1)), 2793⟩,
    ⟨.both (.slice 20 12 3090#12) (.both (.slice 5 11 1288#11) (.slice 0 1 0#1)), 2794⟩,
    ⟨.both (.slice 21 11 1545#11) (.both (.slice 5 12 1416#12) (.slice 0 1 1#1)), 2795⟩,
    ⟨.both (.slice 20 12 3090#12) (.both (.slice 5 11 1288#11) (.slice 0 1 1#1)), 2796⟩,
    ⟨.both (.slice 21 11 1545#11) (.both (.slice 5 13 1480#13) (.slice 0 2 0#2)), 2797⟩,
    ⟨.both (.slice 20 12 3090#12) (.both (.slice 5 11 1352#11) (.slice 0 2 0#2)), 2798⟩,
    ⟨.both (.slice 21 11 1545#11) (.both (.slice 5 13 1480#13) (.slice 0 2 1#2)), 2799⟩,
    ⟨.both (.slice 20 12 3090#12) (.both (.slice 5 11 1352#11) (.slice 0 2 1#2)), 2800⟩,
    ⟨.both (.slice 21 11 1545#11) (.both (.slice 5 12 1417#12) (.slice 0 1 0#1)), 2801⟩,
    ⟨.both (.slice 20 12 3090#12) (.both (.slice 5 11 1289#11) (.slice 0 1 0#1)), 2802⟩,
    ⟨.both (.slice 21 11 1545#11) (.both (.slice 5 12 1417#12) (.slice 0 1 1#1)), 2803⟩,
    ⟨.both (.slice 20 12 3090#12) (.both (.slice 5 11 1289#11) (.slice 0 1 1#1)), 2804⟩,
    ⟨.both (.slice 21 11 1545#11) (.both (.slice 5 13 1481#13) (.slice 0 2 0#2)), 2805⟩,
    ⟨.both (.slice 20 12 3090#12) (.both (.slice 5 11 1353#11) (.slice 0 2 0#2)), 2806⟩,
    ⟨.both (.slice 21 11 1545#11) (.both (.slice 5 13 1481#13) (.slice 0 2 1#2)), 2807⟩,
    ⟨.both (.slice 20 12 3090#12) (.both (.slice 5 11 1353#11) (.slice 0 2 1#2)), 2808⟩,
    ⟨.both (.slice 10 22 3172408#22) (.slice 0 1 0#1), 2809⟩,
    ⟨.both (.slice 10 22 3172408#22) (.slice 0 1 1#1), 2810⟩,
    ⟨.both (.slice 21 11 1545#11) (.both (.slice 10 6 48#6) (.slice 0 1 0#1)), 2811⟩,
    ⟨.both (.slice 21 11 1545#11) (.both (.slice 10 6 50#6) (.slice 0 2 0#2)), 2812⟩
  ]

noncomputable def actions {real : Type} [Sail.SailReal real] (pc : Int) (w : BitVec
    32) : List (SailM Unit) :=
  [
    (decode_FMLS_ZA_ZZW_4x4_16 (fld w 22 1) (fld w 18 3) (fld w 13 2) (fld w 7 3) (fld w 4 1) (fld w
        0 3)),
    (decode_BFMLA_ZA_ZZW_4x4_16 (fld w 22 1) (fld w 18 3) (fld w 13 2) (fld w 7 3) (fld w 4 1) (fld
        w 0 3)),
    (decode_BFMLS_ZA_ZZW_4x4_16 (fld w 22 1) (fld w 18 3) (fld w 13 2) (fld w 7 3) (fld w 4 1) (fld
        w 0 3)),
    (decode_FMLA_ZA_ZZV_4x1_16 (fld w 22 1) (fld w 16 4) (fld w 13 2) (fld w 5 5) (fld w 3 1) (fld w
        0 3)),
    (decode_FMLS_ZA_ZZV_4x1_16 (fld w 22 1) (fld w 16 4) (fld w 13 2) (fld w 5 5) (fld w 3 1) (fld w
        0 3)),
    (decode_BFMLA_ZA_ZZV_4x1_16 (fld w 22 1) (fld w 16 4) (fld w 13 2) (fld w 5 5) (fld w 3 1) (fld
        w 0 3)),
    (decode_BFMLS_ZA_ZZV_4x1_16 (fld w 22 1) (fld w 16 4) (fld w 13 2) (fld w 5 5) (fld w 3 1) (fld
        w 0 3)),
    (decode_FMLA_ZA_ZZi_H2xi (fld w 16 4) (fld w 13 2) (fld w 10 2) (fld w 6 4) (fld w 4 1) (fld w 3
        1) (fld w 0 3)),
    (decode_FMLS_ZA_ZZi_H2xi (fld w 16 4) (fld w 13 2) (fld w 10 2) (fld w 6 4) (fld w 4 1) (fld w 3
        1) (fld w 0 3)),
    (decode_BFMLA_ZA_ZZi_H2xi (fld w 16 4) (fld w 13 2) (fld w 10 2) (fld w 6 4) (fld w 4 1) (fld w
        3 1) (fld w 0 3)),
    (decode_BFMLS_ZA_ZZi_H2xi (fld w 16 4) (fld w 13 2) (fld w 10 2) (fld w 6 4) (fld w 4 1) (fld w
        3 1) (fld w 0 3)),
    (decode_FMLA_ZA_ZZi_H4xi (fld w 16 4) (fld w 13 2) (fld w 10 2) (fld w 7 3) (fld w 4 1) (fld w 3
        1) (fld w 0 3)),
    (decode_FMLS_ZA_ZZi_H4xi (fld w 16 4) (fld w 13 2) (fld w 10 2) (fld w 7 3) (fld w 4 1) (fld w 3
        1) (fld w 0 3)),
    (decode_BFMLA_ZA_ZZi_H4xi (fld w 16 4) (fld w 13 2) (fld w 10 2) (fld w 7 3) (fld w 4 1) (fld w
        3 1) (fld w 0 3)),
    (decode_BFMLS_ZA_ZZi_H4xi (fld w 16 4) (fld w 13 2) (fld w 10 2) (fld w 7 3) (fld w 4 1) (fld w
        3 1) (fld w 0 3)),
    (decode_BFMAX_MZ_ZZW_2x2 (fld w 22 2) (fld w 17 4) (fld w 1 4)),
    (decode_BFMAX_MZ_ZZV_2x1 (fld w 22 2) (fld w 16 4) (fld w 1 4)),
    (decode_BFMIN_MZ_ZZW_2x2 (fld w 22 2) (fld w 17 4) (fld w 1 4)),
    (decode_BFMIN_MZ_ZZV_2x1 (fld w 22 2) (fld w 16 4) (fld w 1 4)),
    (decode_BFMAX_MZ_ZZW_4x4 (fld w 22 2) (fld w 18 3) (fld w 2 3)),
    (decode_BFMAX_MZ_ZZV_4x1 (fld w 22 2) (fld w 16 4) (fld w 2 3)),
    (decode_BFMIN_MZ_ZZW_4x4 (fld w 22 2) (fld w 18 3) (fld w 2 3)),
    (decode_BFMIN_MZ_ZZV_4x1 (fld w 22 2) (fld w 16 4) (fld w 2 3)),
    (decode_BFMAXNM_MZ_ZZW_2x2 (fld w 22 2) (fld w 17 4) (fld w 1 4)),
    (decode_BFMAXNM_MZ_ZZV_2x1 (fld w 22 2) (fld w 16 4) (fld w 1 4)),
    (decode_BFMINNM_MZ_ZZW_2x2 (fld w 22 2) (fld w 17 4) (fld w 1 4)),
    (decode_BFMINNM_MZ_ZZV_2x1 (fld w 22 2) (fld w 16 4) (fld w 1 4)),
    (decode_BFMAXNM_MZ_ZZW_4x4 (fld w 22 2) (fld w 18 3) (fld w 2 3)),
    (decode_BFMAXNM_MZ_ZZV_4x1 (fld w 22 2) (fld w 16 4) (fld w 2 3)),
    (decode_BFMINNM_MZ_ZZW_4x4 (fld w 22 2) (fld w 18 3) (fld w 2 3)),
    (decode_BFMINNM_MZ_ZZV_4x1 (fld w 22 2) (fld w 16 4) (fld w 2 3)),
    (decode_FCVT_MZ2_Z__ (fld w 5 5) (fld w 1 4) (fld w 0 1)),
    (decode_FCVTL_MZ2_Z__ (fld w 5 5) (fld w 1 4) (fld w 0 1)),
    (decode_BFCLAMP_MZ_ZZ_2 (fld w 22 2) (fld w 16 5) (fld w 5 5) (fld w 1 4)),
    (decode_BFCLAMP_MZ_ZZ_4 (fld w 22 2) (fld w 16 5) (fld w 5 5) (fld w 2 3))
  ]

noncomputable def entries {real : Type} [Sail.SailReal real] (pc : Int) (word : BitVec
    32) : List Arm :=
  routes.zipWith (fun r a => ⟨r, a⟩) (actions (real := real) pc word)

theorem entries_routes {real : Type} [Sail.SailReal real] (pc : Int) (word : BitVec 32) :
    (entries (real := real) pc word).map Arm.route = routes := by
  rfl

theorem exactSegment {real : Type} [Sail.SailReal real] (pc : Int) (word : BitVec 32) :
    __DecodeA64_SME__seg16 (real := real) pc word = runTerminal word (entries (real :=
        real) pc word) := by
  unfold __DecodeA64_SME__seg16 entries routes actions
  simp (config := {decide := true}) only [List.zipWith, runTerminal, terminalFallback, fld,
      Guard.test,
    Sail.BitVec.extractLsb, BitVec.extractLsb, Sail.BitVec.castWidth_eq, Nat.reduceSub,
        Nat.reduceAdd,
    singletonSlice, BitVec.extractLsb'_eq_self, Bool.and_assoc, Bool.or_assoc] <;> rfl

end IsaWitness.ModelIface.Decode.Groups.SME.S16
