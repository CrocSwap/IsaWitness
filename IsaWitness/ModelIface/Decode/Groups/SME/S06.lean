/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.SimdRouting

@[expose] public section

/-! Scratch probe: SME segment 6 as a route table (D776). -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode.SimdRouting
set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.Groups.SME.S06

def routes : List Route :=
  [
    ⟨.both (.slice 20 12 3093#12) (.both (.slice 15 1 1#1) (.both (.slice 12 1 0#1) (.slice 3 4
        2#4))), 2410⟩,
    ⟨.both (.slice 20 12 3101#12) (.both (.slice 15 1 1#1) (.both (.slice 11 2 0#2) (.slice 3 4
        0#4))), 2411⟩,
    ⟨.both (.slice 20 12 3101#12) (.both (.slice 15 1 1#1) (.both (.slice 11 2 0#2) (.slice 3 4
        2#4))), 2412⟩,
    ⟨.both (.slice 21 11 1549#11) (.both (.slice 15 2 0#2) (.both (.slice 10 3 4#3) (.slice 3 3
        2#3))), 2413⟩,
    ⟨.both (.slice 20 12 3090#12) (.both (.slice 15 1 0#1) (.both (.slice 10 3 4#3) (.slice 3 2
        2#2))), 2414⟩,
    ⟨.both (.slice 21 11 1549#11) (.both (.slice 15 2 0#2) (.both (.slice 10 3 4#3) (.slice 3 3
        0#3))), 2415⟩,
    ⟨.both (.slice 20 12 3090#12) (.both (.slice 15 1 0#1) (.both (.slice 10 3 4#3) (.slice 3 2
        0#2))), 2416⟩,
    ⟨.both (.slice 21 11 1549#11) (.both (.slice 15 3 2#3) (.both (.slice 10 3 4#3) (.slice 3 4
        2#4))), 2417⟩,
    ⟨.both (.slice 20 12 3091#12) (.both (.slice 15 1 0#1) (.both (.slice 10 3 4#3) (.slice 3 2
        2#2))), 2418⟩,
    ⟨.both (.slice 21 11 1549#11) (.both (.slice 15 3 2#3) (.both (.slice 10 3 4#3) (.slice 3 4
        0#4))), 2419⟩,
    ⟨.both (.slice 20 12 3091#12) (.both (.slice 15 1 0#1) (.both (.slice 10 3 4#3) (.slice 3 2
        0#2))), 2420⟩,
    ⟨.both (.slice 20 12 3093#12) (.both (.slice 15 1 0#1) (.both (.slice 12 1 1#1) (.slice 3 3
        3#3))), 2421⟩,
    ⟨.both (.slice 20 12 3093#12) (.both (.slice 15 1 1#1) (.both (.slice 12 1 1#1) (.slice 3 4
        3#4))), 2422⟩,
    ⟨.both (.slice 20 12 3093#12) (.both (.slice 15 1 0#1) (.both (.slice 12 1 1#1) (.slice 3 3
        1#3))), 2423⟩,
    ⟨.both (.slice 20 12 3093#12) (.both (.slice 15 1 1#1) (.both (.slice 12 1 1#1) (.slice 3 4
        1#4))), 2424⟩,
    ⟨.both (.slice 20 12 3093#12) (.both (.slice 15 1 0#1) (.both (.slice 12 1 0#1) (.slice 3 3
        3#3))), 2425⟩,
    ⟨.both (.slice 20 12 3093#12) (.both (.slice 15 1 0#1) (.both (.slice 12 1 0#1) (.slice 3 3
        1#3))), 2426⟩,
    ⟨.both (.slice 20 12 3090#12) (.both (.slice 15 1 0#1) (.both (.slice 10 3 3#3) (.slice 3 2
        2#2))), 2427⟩,
    ⟨.both (.slice 21 11 1549#11) (.both (.slice 15 2 0#2) (.both (.slice 10 3 2#3) (.slice 2 4
        4#4))), 2428⟩,
    ⟨.both (.slice 20 12 3090#12) (.both (.slice 15 1 0#1) (.both (.slice 10 3 2#3) (.slice 2 3
        4#3))), 2429⟩,
    ⟨.both (.slice 21 11 1549#11) (.both (.slice 15 3 2#3) (.both (.slice 10 3 2#3) (.slice 2 5
        4#5))), 2430⟩,
    ⟨.both (.slice 20 12 3091#12) (.both (.slice 15 1 0#1) (.both (.slice 10 3 2#3) (.slice 2 3
        4#3))), 2431⟩,
    ⟨.both (.slice 20 12 3090#12) (.both (.slice 15 1 0#1) (.both (.slice 10 3 3#3) (.slice 3 2
        3#2))), 2432⟩,
    ⟨.both (.slice 21 11 1549#11) (.both (.slice 15 2 0#2) (.both (.slice 10 3 2#3) (.slice 2 4
        6#4))), 2433⟩,
    ⟨.both (.slice 20 12 3090#12) (.both (.slice 15 1 0#1) (.both (.slice 10 3 2#3) (.slice 2 3
        6#3))), 2434⟩,
    ⟨.both (.slice 21 11 1549#11) (.both (.slice 15 3 2#3) (.both (.slice 10 3 2#3) (.slice 2 5
        6#5))), 2435⟩,
    ⟨.both (.slice 20 12 3091#12) (.both (.slice 15 1 0#1) (.both (.slice 10 3 2#3) (.slice 2 3
        6#3))), 2436⟩,
    ⟨.both (.slice 20 12 3096#12) (.both (.slice 12 1 1#1) (.slice 3 2 2#2)), 2437⟩,
    ⟨.both (.slice 20 12 3097#12) (.both (.slice 15 1 0#1) (.both (.slice 12 1 1#1) (.slice 3 3
        2#3))), 2438⟩,
    ⟨.both (.slice 20 12 3097#12) (.both (.slice 15 1 1#1) (.both (.slice 12 1 1#1) (.slice 3 4
        2#4))), 2439⟩,
    ⟨.both (.slice 20 12 3096#12) (.both (.slice 12 1 1#1) (.slice 3 2 3#2)), 2440⟩,
    ⟨.both (.slice 20 12 3097#12) (.both (.slice 15 1 0#1) (.both (.slice 12 1 1#1) (.slice 3 3
        3#3))), 2441⟩,
    ⟨.both (.slice 20 12 3097#12) (.both (.slice 15 1 1#1) (.both (.slice 12 1 1#1) (.slice 3 4
        3#4))), 2442⟩,
    ⟨.both (.slice 20 12 3090#12) (.both (.slice 15 1 0#1) (.both (.slice 10 3 3#3) (.slice 3 2
        0#2))), 2443⟩,
    ⟨.both (.slice 21 11 1549#11) (.both (.slice 15 2 0#2) (.both (.slice 10 3 2#3) (.slice 2 4
        0#4))), 2444⟩,
    ⟨.both (.slice 20 12 3090#12) (.both (.slice 15 1 0#1) (.both (.slice 10 3 2#3) (.slice 2 3
        0#3))), 2445⟩
  ]

noncomputable def actions {real : Type} [Sail.SailReal real] (pc : Int) (w : BitVec
    32) : List (SailM Unit) :=
  [
    (decode_FMLS_ZA_ZZi_S4xi (fld w 16 4) (fld w 13 2) (fld w 10 2) (fld w 7 3) (fld w 4 1) (fld w 0
        3)),
    (decode_FMLA_ZA_ZZi_D4xi (fld w 16 4) (fld w 13 2) (fld w 10 1) (fld w 7 3) (fld w 4 1) (fld w 0
        3)),
    (decode_FMLS_ZA_ZZi_D4xi (fld w 16 4) (fld w 13 2) (fld w 10 1) (fld w 7 3) (fld w 4 1) (fld w 0
        3)),
    (decode_BFDOT_ZA_ZZW_2x2 (fld w 17 4) (fld w 13 2) (fld w 6 4) (fld w 0 3)),
    (decode_BFDOT_ZA_ZZV_2x1 (fld w 16 4) (fld w 13 2) (fld w 5 5) (fld w 0 3)),
    (decode_FDOT_ZA_ZZW_2x2 (fld w 17 4) (fld w 13 2) (fld w 6 4) (fld w 0 3)),
    (decode_FDOT_ZA_ZZV_2x1 (fld w 16 4) (fld w 13 2) (fld w 5 5) (fld w 0 3)),
    (decode_BFDOT_ZA_ZZW_4x4 (fld w 18 3) (fld w 13 2) (fld w 7 3) (fld w 0 3)),
    (decode_BFDOT_ZA_ZZV_4x1 (fld w 16 4) (fld w 13 2) (fld w 5 5) (fld w 0 3)),
    (decode_FDOT_ZA_ZZW_4x4 (fld w 18 3) (fld w 13 2) (fld w 7 3) (fld w 0 3)),
    (decode_FDOT_ZA_ZZV_4x1 (fld w 16 4) (fld w 13 2) (fld w 5 5) (fld w 0 3)),
    (decode_BFDOT_ZA_ZZi_2xi (fld w 16 4) (fld w 13 2) (fld w 10 2) (fld w 6 4) (fld w 0 3)),
    (decode_BFDOT_ZA_ZZi_4xi (fld w 16 4) (fld w 13 2) (fld w 10 2) (fld w 7 3) (fld w 0 3)),
    (decode_FDOT_ZA_ZZi_2xi (fld w 16 4) (fld w 13 2) (fld w 10 2) (fld w 6 4) (fld w 0 3)),
    (decode_FDOT_ZA_ZZi_4xi (fld w 16 4) (fld w 13 2) (fld w 10 2) (fld w 7 3) (fld w 0 3)),
    (decode_BFVDOT_ZA_ZZi_2xi (fld w 16 4) (fld w 13 2) (fld w 10 2) (fld w 6 4) (fld w 0 3)),
    (decode_FVDOT_ZA_ZZi_2xi (fld w 16 4) (fld w 13 2) (fld w 10 2) (fld w 6 4) (fld w 0 3)),
    (decode_BFMLAL_ZA_ZZV_1 (fld w 16 4) (fld w 13 2) (fld w 5 5) (fld w 3 1) (fld w 0 3)),
    (decode_BFMLAL_ZA_ZZW_2x2 (fld w 17 4) (fld w 13 2) (fld w 6 4) (fld w 3 1) (fld w 0 2)),
    (decode_BFMLAL_ZA_ZZV_2x1 (fld w 16 4) (fld w 13 2) (fld w 5 5) (fld w 3 1) (fld w 0 2)),
    (decode_BFMLAL_ZA_ZZW_4x4 (fld w 18 3) (fld w 13 2) (fld w 7 3) (fld w 3 1) (fld w 0 2)),
    (decode_BFMLAL_ZA_ZZV_4x1 (fld w 16 4) (fld w 13 2) (fld w 5 5) (fld w 3 1) (fld w 0 2)),
    (decode_BFMLSL_ZA_ZZV_1 (fld w 16 4) (fld w 13 2) (fld w 5 5) (fld w 3 1) (fld w 0 3)),
    (decode_BFMLSL_ZA_ZZW_2x2 (fld w 17 4) (fld w 13 2) (fld w 6 4) (fld w 3 1) (fld w 0 2)),
    (decode_BFMLSL_ZA_ZZV_2x1 (fld w 16 4) (fld w 13 2) (fld w 5 5) (fld w 3 1) (fld w 0 2)),
    (decode_BFMLSL_ZA_ZZW_4x4 (fld w 18 3) (fld w 13 2) (fld w 7 3) (fld w 3 1) (fld w 0 2)),
    (decode_BFMLSL_ZA_ZZV_4x1 (fld w 16 4) (fld w 13 2) (fld w 5 5) (fld w 3 1) (fld w 0 2)),
    (decode_BFMLAL_ZA_ZZi_1 (fld w 16 4) (fld w 15 1) (fld w 13 2) (fld w 10 2) (fld w 5 5) (fld w 3
        1) (fld w 0 3)),
    (decode_BFMLAL_ZA_ZZi_2xi (fld w 16 4) (fld w 13 2) (fld w 10 2) (fld w 6 4) (fld w 3 1) (fld w
        2 1) (fld w 0 2)),
    (decode_BFMLAL_ZA_ZZi_4xi (fld w 16 4) (fld w 13 2) (fld w 10 2) (fld w 7 3) (fld w 3 1) (fld w
        2 1) (fld w 0 2)),
    (decode_BFMLSL_ZA_ZZi_1 (fld w 16 4) (fld w 15 1) (fld w 13 2) (fld w 10 2) (fld w 5 5) (fld w 3
        1) (fld w 0 3)),
    (decode_BFMLSL_ZA_ZZi_2xi (fld w 16 4) (fld w 13 2) (fld w 10 2) (fld w 6 4) (fld w 3 1) (fld w
        2 1) (fld w 0 2)),
    (decode_BFMLSL_ZA_ZZi_4xi (fld w 16 4) (fld w 13 2) (fld w 10 2) (fld w 7 3) (fld w 3 1) (fld w
        2 1) (fld w 0 2)),
    (decode_FMLAL_ZA_ZZV_1 (fld w 16 4) (fld w 13 2) (fld w 5 5) (fld w 3 1) (fld w 0 3)),
    (decode_FMLAL_ZA_ZZW_2x2 (fld w 17 4) (fld w 13 2) (fld w 6 4) (fld w 3 1) (fld w 0 2)),
    (decode_FMLAL_ZA_ZZV_2x1 (fld w 16 4) (fld w 13 2) (fld w 5 5) (fld w 3 1) (fld w 0 2))
  ]

noncomputable def entries {real : Type} [Sail.SailReal real] (pc : Int) (word : BitVec
    32) : List Arm :=
  routes.zipWith (fun r a => ⟨r, a⟩) (actions (real := real) pc word)

theorem entries_routes {real : Type} [Sail.SailReal real] (pc : Int) (word : BitVec 32) :
    (entries (real := real) pc word).map Arm.route = routes := by
  rfl

theorem exactSegment {real : Type} [Sail.SailReal real] (pc : Int) (word : BitVec 32) :
    __DecodeA64_SME__seg6 (real := real) pc word = runSegment word (entries (real :=
        real) pc word) := by
  unfold __DecodeA64_SME__seg6 entries routes actions
  simp (config := {decide := true}) only [List.zipWith, runSegment, fld, Guard.test,
    Sail.BitVec.extractLsb, BitVec.extractLsb, Sail.BitVec.castWidth_eq, Nat.reduceSub,
        Nat.reduceAdd,
    singletonSlice, BitVec.extractLsb'_eq_self, Bool.and_assoc, Bool.or_assoc] <;> rfl

end IsaWitness.ModelIface.Decode.Groups.SME.S06
