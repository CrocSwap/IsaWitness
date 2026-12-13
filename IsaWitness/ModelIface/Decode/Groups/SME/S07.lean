/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.SimdRouting

@[expose] public section

/-! Scratch probe: SME segment 7 as a route table (D776). -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode.SimdRouting
set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.Groups.SME.S07

def routes : List Route :=
  [
    ⟨.both (.slice 21 11 1549#11) (.both (.slice 15 3 2#3) (.both (.slice 10 3 2#3) (.slice 2 5
        0#5))), 2446⟩,
    ⟨.both (.slice 20 12 3091#12) (.both (.slice 15 1 0#1) (.both (.slice 10 3 2#3) (.slice 2 3
        0#3))), 2447⟩,
    ⟨.both (.slice 20 12 3096#12) (.both (.slice 12 1 1#1) (.slice 3 2 0#2)), 2448⟩,
    ⟨.both (.slice 20 12 3097#12) (.both (.slice 15 1 0#1) (.both (.slice 12 1 1#1) (.slice 3 3
        0#3))), 2449⟩,
    ⟨.both (.slice 20 12 3097#12) (.both (.slice 15 1 1#1) (.both (.slice 12 1 1#1) (.slice 3 4
        0#4))), 2450⟩,
    ⟨.both (.slice 20 12 3090#12) (.both (.slice 15 1 0#1) (.both (.slice 10 3 3#3) (.slice 3 2
        1#2))), 2451⟩,
    ⟨.both (.slice 21 11 1549#11) (.both (.slice 15 2 0#2) (.both (.slice 10 3 2#3) (.slice 2 4
        2#4))), 2452⟩,
    ⟨.both (.slice 20 12 3090#12) (.both (.slice 15 1 0#1) (.both (.slice 10 3 2#3) (.slice 2 3
        2#3))), 2453⟩,
    ⟨.both (.slice 21 11 1549#11) (.both (.slice 15 3 2#3) (.both (.slice 10 3 2#3) (.slice 2 5
        2#5))), 2454⟩,
    ⟨.both (.slice 20 12 3091#12) (.both (.slice 15 1 0#1) (.both (.slice 10 3 2#3) (.slice 2 3
        2#3))), 2455⟩,
    ⟨.both (.slice 20 12 3096#12) (.both (.slice 12 1 1#1) (.slice 3 2 1#2)), 2456⟩,
    ⟨.both (.slice 20 12 3097#12) (.both (.slice 15 1 0#1) (.both (.slice 12 1 1#1) (.slice 3 3
        1#3))), 2457⟩,
    ⟨.both (.slice 20 12 3097#12) (.both (.slice 15 1 1#1) (.both (.slice 12 1 1#1) (.slice 3 4
        1#4))), 2458⟩,
    ⟨.both (.slice 24 8 193#8) (.both (.slice 21 1 1#1) (.both (.slice 5 12 1416#12) (.slice 0 1
        0#1))), 2459⟩,
    ⟨.both (.slice 24 8 193#8) (.both (.slice 20 2 2#2) (.both (.slice 5 11 1288#11) (.slice 0 1
        0#1))), 2460⟩,
    ⟨.both (.slice 24 8 193#8) (.both (.slice 21 1 1#1) (.both (.slice 5 12 1416#12) (.slice 0 1
        1#1))), 2461⟩,
    ⟨.both (.slice 24 8 193#8) (.both (.slice 20 2 2#2) (.both (.slice 5 11 1288#11) (.slice 0 1
        1#1))), 2462⟩,
    ⟨.both (.slice 24 8 193#8) (.both (.slice 21 1 1#1) (.both (.slice 5 13 1480#13) (.slice 0 2
        0#2))), 2463⟩,
    ⟨.both (.slice 24 8 193#8) (.both (.slice 20 2 2#2) (.both (.slice 5 11 1352#11) (.slice 0 2
        0#2))), 2464⟩,
    ⟨.both (.slice 24 8 193#8) (.both (.slice 21 1 1#1) (.both (.slice 5 13 1480#13) (.slice 0 2
        1#2))), 2465⟩,
    ⟨.both (.slice 24 8 193#8) (.both (.slice 20 2 2#2) (.both (.slice 5 11 1352#11) (.slice 0 2
        1#2))), 2466⟩,
    ⟨.both (.slice 24 8 193#8) (.both (.slice 21 1 1#1) (.both (.slice 5 12 1417#12) (.slice 0 1
        0#1))), 2467⟩,
    ⟨.both (.slice 24 8 193#8) (.both (.slice 20 2 2#2) (.both (.slice 5 11 1289#11) (.slice 0 1
        0#1))), 2468⟩,
    ⟨.both (.slice 24 8 193#8) (.both (.slice 21 1 1#1) (.both (.slice 5 12 1417#12) (.slice 0 1
        1#1))), 2469⟩,
    ⟨.both (.slice 24 8 193#8) (.both (.slice 20 2 2#2) (.both (.slice 5 11 1289#11) (.slice 0 1
        1#1))), 2470⟩,
    ⟨.both (.slice 24 8 193#8) (.both (.slice 21 1 1#1) (.both (.slice 5 13 1481#13) (.slice 0 2
        0#2))), 2471⟩,
    ⟨.both (.slice 24 8 193#8) (.both (.slice 20 2 2#2) (.both (.slice 5 11 1353#11) (.slice 0 2
        0#2))), 2472⟩,
    ⟨.both (.slice 24 8 193#8) (.both (.slice 21 1 1#1) (.both (.slice 5 13 1481#13) (.slice 0 2
        1#2))), 2473⟩,
    ⟨.both (.slice 24 8 193#8) (.both (.slice 20 2 2#2) (.both (.slice 5 11 1353#11) (.slice 0 2
        1#2))), 2474⟩,
    ⟨.both (.slice 24 8 193#8) (.both (.slice 21 1 1#1) (.both (.slice 10 6 48#6) (.slice 0 1
        0#1))), 2475⟩,
    ⟨.both (.slice 24 8 193#8) (.both (.slice 21 1 1#1) (.both (.slice 10 6 50#6) (.slice 0 2
        0#2))), 2476⟩,
    ⟨.both (.slice 10 22 3168312#22) (.slice 5 1 0#1), 2477⟩,
    ⟨.both (.slice 10 22 3164216#22) (.slice 5 1 0#1), 2478⟩,
    ⟨.both (.slice 10 22 3168312#22) (.slice 5 1 1#1), 2479⟩,
    ⟨.both (.slice 10 22 3164216#22) (.slice 5 1 1#1), 2480⟩,
    ⟨.both (.slice 10 22 3164280#22) (.both (.slice 5 1 1#1) (.slice 0 1 0#1)), 2481⟩,
    ⟨.both (.slice 10 22 3165304#22) (.both (.slice 5 2 1#2) (.slice 0 2 0#2)), 2482⟩,
    ⟨.both (.slice 10 22 3164280#22) (.both (.slice 5 1 0#1) (.slice 0 1 0#1)), 2483⟩,
    ⟨.both (.slice 10 22 3165304#22) (.both (.slice 5 2 0#2) (.slice 0 2 0#2)), 2484⟩,
    ⟨.both (.slice 10 22 3164344#22) (.both (.slice 5 1 1#1) (.slice 0 1 0#1)), 2485⟩,
    ⟨.both (.slice 10 22 3165368#22) (.both (.slice 5 2 1#2) (.slice 0 2 0#2)), 2486⟩
  ]

noncomputable def actions {real : Type} [Sail.SailReal real] (pc : Int) (w : BitVec
    32) : List (SailM Unit) :=
  [
    (decode_FMLAL_ZA_ZZW_4x4 (fld w 18 3) (fld w 13 2) (fld w 7 3) (fld w 3 1) (fld w 0 2)),
    (decode_FMLAL_ZA_ZZV_4x1 (fld w 16 4) (fld w 13 2) (fld w 5 5) (fld w 3 1) (fld w 0 2)),
    (decode_FMLAL_ZA_ZZi_1 (fld w 16 4) (fld w 15 1) (fld w 13 2) (fld w 10 2) (fld w 5 5) (fld w 3
        1) (fld w 0 3)),
    (decode_FMLAL_ZA_ZZi_2xi (fld w 16 4) (fld w 13 2) (fld w 10 2) (fld w 6 4) (fld w 3 1) (fld w 2
        1) (fld w 0 2)),
    (decode_FMLAL_ZA_ZZi_4xi (fld w 16 4) (fld w 13 2) (fld w 10 2) (fld w 7 3) (fld w 3 1) (fld w 2
        1) (fld w 0 2)),
    (decode_FMLSL_ZA_ZZV_1 (fld w 16 4) (fld w 13 2) (fld w 5 5) (fld w 3 1) (fld w 0 3)),
    (decode_FMLSL_ZA_ZZW_2x2 (fld w 17 4) (fld w 13 2) (fld w 6 4) (fld w 3 1) (fld w 0 2)),
    (decode_FMLSL_ZA_ZZV_2x1 (fld w 16 4) (fld w 13 2) (fld w 5 5) (fld w 3 1) (fld w 0 2)),
    (decode_FMLSL_ZA_ZZW_4x4 (fld w 18 3) (fld w 13 2) (fld w 7 3) (fld w 3 1) (fld w 0 2)),
    (decode_FMLSL_ZA_ZZV_4x1 (fld w 16 4) (fld w 13 2) (fld w 5 5) (fld w 3 1) (fld w 0 2)),
    (decode_FMLSL_ZA_ZZi_1 (fld w 16 4) (fld w 15 1) (fld w 13 2) (fld w 10 2) (fld w 5 5) (fld w 3
        1) (fld w 0 3)),
    (decode_FMLSL_ZA_ZZi_2xi (fld w 16 4) (fld w 13 2) (fld w 10 2) (fld w 6 4) (fld w 3 1) (fld w 2
        1) (fld w 0 2)),
    (decode_FMLSL_ZA_ZZi_4xi (fld w 16 4) (fld w 13 2) (fld w 10 2) (fld w 7 3) (fld w 3 1) (fld w 2
        1) (fld w 0 2)),
    (decode_FMAX_MZ_ZZW_2x2 (fld w 22 2) (fld w 17 4) (fld w 1 4)),
    (decode_FMAX_MZ_ZZV_2x1 (fld w 22 2) (fld w 16 4) (fld w 1 4)),
    (decode_FMIN_MZ_ZZW_2x2 (fld w 22 2) (fld w 17 4) (fld w 1 4)),
    (decode_FMIN_MZ_ZZV_2x1 (fld w 22 2) (fld w 16 4) (fld w 1 4)),
    (decode_FMAX_MZ_ZZW_4x4 (fld w 22 2) (fld w 18 3) (fld w 2 3)),
    (decode_FMAX_MZ_ZZV_4x1 (fld w 22 2) (fld w 16 4) (fld w 2 3)),
    (decode_FMIN_MZ_ZZW_4x4 (fld w 22 2) (fld w 18 3) (fld w 2 3)),
    (decode_FMIN_MZ_ZZV_4x1 (fld w 22 2) (fld w 16 4) (fld w 2 3)),
    (decode_FMAXNM_MZ_ZZW_2x2 (fld w 22 2) (fld w 17 4) (fld w 1 4)),
    (decode_FMAXNM_MZ_ZZV_2x1 (fld w 22 2) (fld w 16 4) (fld w 1 4)),
    (decode_FMINNM_MZ_ZZW_2x2 (fld w 22 2) (fld w 17 4) (fld w 1 4)),
    (decode_FMINNM_MZ_ZZV_2x1 (fld w 22 2) (fld w 16 4) (fld w 1 4)),
    (decode_FMAXNM_MZ_ZZW_4x4 (fld w 22 2) (fld w 18 3) (fld w 2 3)),
    (decode_FMAXNM_MZ_ZZV_4x1 (fld w 22 2) (fld w 16 4) (fld w 2 3)),
    (decode_FMINNM_MZ_ZZW_4x4 (fld w 22 2) (fld w 18 3) (fld w 2 3)),
    (decode_FMINNM_MZ_ZZV_4x1 (fld w 22 2) (fld w 16 4) (fld w 2 3)),
    (decode_FCLAMP_MZ_ZZ_2 (fld w 22 2) (fld w 16 5) (fld w 5 5) (fld w 1 4)),
    (decode_FCLAMP_MZ_ZZ_4 (fld w 22 2) (fld w 16 5) (fld w 5 5) (fld w 2 3)),
    (decode_BFCVT_Z_MZ2__ (fld w 6 4) (fld w 5 1) (fld w 0 5)),
    (decode_FCVT_Z_MZ2__ (fld w 6 4) (fld w 5 1) (fld w 0 5)),
    (decode_BFCVTN_Z_MZ2__ (fld w 6 4) (fld w 5 1) (fld w 0 5)),
    (decode_FCVTN_Z_MZ2__ (fld w 6 4) (fld w 5 1) (fld w 0 5)),
    (decode_FCVTZU_MZ_Z_2 (fld w 6 4) (fld w 5 1) (fld w 1 4)),
    (decode_FCVTZU_MZ_Z_4 (fld w 7 3) (fld w 5 1) (fld w 2 3)),
    (decode_FCVTZS_MZ_Z_2 (fld w 6 4) (fld w 5 1) (fld w 1 4)),
    (decode_FCVTZS_MZ_Z_4 (fld w 7 3) (fld w 5 1) (fld w 2 3)),
    (decode_UCVTF_MZ_Z_2 (fld w 6 4) (fld w 5 1) (fld w 1 4)),
    (decode_UCVTF_MZ_Z_4 (fld w 7 3) (fld w 5 1) (fld w 2 3))
  ]

noncomputable def entries {real : Type} [Sail.SailReal real] (pc : Int) (word : BitVec
    32) : List Arm :=
  routes.zipWith (fun r a => ⟨r, a⟩) (actions (real := real) pc word)

theorem entries_routes {real : Type} [Sail.SailReal real] (pc : Int) (word : BitVec 32) :
    (entries (real := real) pc word).map Arm.route = routes := by
  rfl

theorem exactSegment {real : Type} [Sail.SailReal real] (pc : Int) (word : BitVec 32) :
    __DecodeA64_SME__seg7 (real := real) pc word = runSegment word (entries (real :=
        real) pc word) := by
  unfold __DecodeA64_SME__seg7 entries routes actions
  simp (config := {decide := true}) only [List.zipWith, runSegment, fld, Guard.test,
    Sail.BitVec.extractLsb, BitVec.extractLsb, Sail.BitVec.castWidth_eq, Nat.reduceSub,
        Nat.reduceAdd,
    singletonSlice, BitVec.extractLsb'_eq_self, Bool.and_assoc, Bool.or_assoc] <;> rfl

end IsaWitness.ModelIface.Decode.Groups.SME.S07
