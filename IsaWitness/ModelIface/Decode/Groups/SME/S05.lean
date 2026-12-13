/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.SimdRouting

@[expose] public section

/-! Scratch probe: SME segment 5 as a route table (D776). -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode.SimdRouting
set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.Groups.SME.S05

def routes : List Route :=
  [
    ⟨.both (.slice 20 12 2582#12) (.both (.slice 13 3 0#3) (.slice 3 1 0#1)), 2377⟩,
    ⟨.both (.slice 20 12 2582#12) (.both (.slice 13 3 1#3) (.slice 3 1 0#1)), 2378⟩,
    ⟨.both (.slice 20 12 2582#12) (.both (.slice 13 3 2#3) (.slice 3 1 0#1)), 2379⟩,
    ⟨.both (.slice 20 12 2582#12) (.both (.slice 13 3 3#3) (.slice 3 1 0#1)), 2380⟩,
    ⟨.both (.slice 20 12 2582#12) (.both (.slice 13 3 4#3) (.slice 2 2 0#2)), 2381⟩,
    ⟨.both (.slice 20 12 2582#12) (.both (.slice 13 3 5#3) (.slice 2 2 0#2)), 2382⟩,
    ⟨.both (.slice 20 12 2582#12) (.both (.slice 13 3 6#3) (.slice 2 2 0#2)), 2383⟩,
    ⟨.both (.slice 20 12 2582#12) (.both (.slice 13 3 7#3) (.slice 2 2 0#2)), 2384⟩,
    ⟨.both (.slice 20 12 2582#12) (.both (.slice 13 3 0#3) (.slice 3 1 1#1)), 2385⟩,
    ⟨.both (.slice 20 12 2582#12) (.both (.slice 13 3 1#3) (.slice 3 1 1#1)), 2386⟩,
    ⟨.both (.slice 20 12 2582#12) (.both (.slice 13 3 2#3) (.slice 3 1 1#1)), 2387⟩,
    ⟨.both (.slice 20 12 2582#12) (.both (.slice 13 3 3#3) (.slice 3 1 1#1)), 2388⟩,
    ⟨.both (.slice 20 12 2582#12) (.both (.slice 13 3 4#3) (.slice 2 2 2#2)), 2389⟩,
    ⟨.both (.slice 20 12 2582#12) (.both (.slice 13 3 5#3) (.slice 2 2 2#2)), 2390⟩,
    ⟨.both (.slice 20 12 2582#12) (.both (.slice 13 3 6#3) (.slice 2 2 2#2)), 2391⟩,
    ⟨.both (.slice 20 12 2582#12) (.both (.slice 13 3 7#3) (.slice 2 2 2#2)), 2392⟩,
    ⟨.both (.slice 23 9 387#9) (.both (.slice 15 7 64#7) (.both (.slice 10 3 7#3) (.slice 3 3
        0#3))), 2393⟩,
    ⟨.both (.slice 23 9 387#9) (.both (.slice 15 7 64#7) (.both (.slice 10 3 7#3) (.slice 3 3
        1#3))), 2394⟩,
    ⟨.both (.slice 23 9 387#9) (.both (.slice 15 7 66#7) (.both (.slice 10 3 7#3) (.slice 3 4
        0#4))), 2395⟩,
    ⟨.both (.slice 23 9 387#9) (.both (.slice 15 7 66#7) (.both (.slice 10 3 7#3) (.slice 3 4
        1#4))), 2396⟩,
    ⟨.both (.slice 23 9 387#9) (.both (.slice 21 1 1#1) (.both (.slice 15 2 0#2) (.both (.slice 10 3
        6#3) (.slice 3 3 0#3)))), 2397⟩,
    ⟨.both (.slice 23 9 387#9) (.both (.slice 21 1 1#1) (.both (.slice 15 2 0#2) (.both (.slice 10 3
        6#3) (.slice 3 3 1#3)))), 2398⟩,
    ⟨.both (.slice 23 9 386#9) (.both (.slice 20 2 2#2) (.both (.slice 15 1 0#1) (.both (.slice 10 3
        6#3) (.slice 3 2 0#2)))), 2399⟩,
    ⟨.both (.slice 23 9 386#9) (.both (.slice 20 2 2#2) (.both (.slice 15 1 0#1) (.both (.slice 10 3
        6#3) (.slice 3 2 1#2)))), 2400⟩,
    ⟨.both (.slice 23 9 387#9) (.both (.slice 21 1 1#1) (.both (.slice 15 3 2#3) (.both (.slice 10 3
        6#3) (.slice 3 4 0#4)))), 2401⟩,
    ⟨.both (.slice 23 9 387#9) (.both (.slice 21 1 1#1) (.both (.slice 15 3 2#3) (.both (.slice 10 3
        6#3) (.slice 3 4 1#4)))), 2402⟩,
    ⟨.both (.slice 23 9 386#9) (.both (.slice 20 2 3#2) (.both (.slice 15 1 0#1) (.both (.slice 10 3
        6#3) (.slice 3 2 0#2)))), 2403⟩,
    ⟨.both (.slice 23 9 386#9) (.both (.slice 20 2 3#2) (.both (.slice 15 1 0#1) (.both (.slice 10 3
        6#3) (.slice 3 2 1#2)))), 2404⟩,
    ⟨.both (.slice 20 12 3093#12) (.both (.slice 15 1 0#1) (.both (.slice 12 1 0#1) (.slice 3 3
        0#3))), 2405⟩,
    ⟨.both (.slice 20 12 3093#12) (.both (.slice 15 1 0#1) (.both (.slice 12 1 0#1) (.slice 3 3
        2#3))), 2406⟩,
    ⟨.both (.slice 20 12 3101#12) (.both (.slice 15 1 0#1) (.both (.slice 11 2 0#2) (.slice 3 3
        0#3))), 2407⟩,
    ⟨.both (.slice 20 12 3101#12) (.both (.slice 15 1 0#1) (.both (.slice 11 2 0#2) (.slice 3 3
        2#3))), 2408⟩,
    ⟨.both (.slice 20 12 3093#12) (.both (.slice 15 1 1#1) (.both (.slice 12 1 0#1) (.slice 3 4
        0#4))), 2409⟩
  ]

noncomputable def actions {real : Type} [Sail.SailReal real] (pc : Int) (w : BitVec
    32) : List (SailM Unit) :=
  [
    (decode_ST1B_MZx_P_BI_2x8 (fld w 16 4) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld w
        3 1) (fld w 0 3)),
    (decode_ST1H_MZx_P_BI_2x8 (fld w 16 4) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld w
        3 1) (fld w 0 3)),
    (decode_ST1W_MZx_P_BI_2x8 (fld w 16 4) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld w
        3 1) (fld w 0 3)),
    (decode_ST1D_MZx_P_BI_2x8 (fld w 16 4) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld w
        3 1) (fld w 0 3)),
    (decode_ST1B_MZx_P_BI_4x4 (fld w 16 4) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld w
        3 1) (fld w 0 2)),
    (decode_ST1H_MZx_P_BI_4x4 (fld w 16 4) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld w
        3 1) (fld w 0 2)),
    (decode_ST1W_MZx_P_BI_4x4 (fld w 16 4) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld w
        3 1) (fld w 0 2)),
    (decode_ST1D_MZx_P_BI_4x4 (fld w 16 4) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld w
        3 1) (fld w 0 2)),
    (decode_STNT1B_MZx_P_BI_2x8 (fld w 16 4) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld
        w 3 1) (fld w 0 3)),
    (decode_STNT1H_MZx_P_BI_2x8 (fld w 16 4) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld
        w 3 1) (fld w 0 3)),
    (decode_STNT1W_MZx_P_BI_2x8 (fld w 16 4) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld
        w 3 1) (fld w 0 3)),
    (decode_STNT1D_MZx_P_BI_2x8 (fld w 16 4) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld
        w 3 1) (fld w 0 3)),
    (decode_STNT1B_MZx_P_BI_4x4 (fld w 16 4) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld
        w 3 1) (fld w 0 2)),
    (decode_STNT1H_MZx_P_BI_4x4 (fld w 16 4) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld
        w 3 1) (fld w 0 2)),
    (decode_STNT1W_MZx_P_BI_4x4 (fld w 16 4) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld
        w 3 1) (fld w 0 2)),
    (decode_STNT1D_MZx_P_BI_4x4 (fld w 16 4) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld
        w 3 1) (fld w 0 2)),
    (decode_FADD_ZA_ZW_2x2 (fld w 22 1) (fld w 13 2) (fld w 6 4) (fld w 3 1) (fld w 0 3)),
    (decode_FSUB_ZA_ZW_2x2 (fld w 22 1) (fld w 13 2) (fld w 6 4) (fld w 3 1) (fld w 0 3)),
    (decode_FADD_ZA_ZW_4x4 (fld w 22 1) (fld w 13 2) (fld w 7 3) (fld w 3 1) (fld w 0 3)),
    (decode_FSUB_ZA_ZW_4x4 (fld w 22 1) (fld w 13 2) (fld w 7 3) (fld w 3 1) (fld w 0 3)),
    (decode_FMLA_ZA_ZZW_2x2 (fld w 22 1) (fld w 17 4) (fld w 13 2) (fld w 6 4) (fld w 3 1) (fld w 0
        3)),
    (decode_FMLS_ZA_ZZW_2x2 (fld w 22 1) (fld w 17 4) (fld w 13 2) (fld w 6 4) (fld w 3 1) (fld w 0
        3)),
    (decode_FMLA_ZA_ZZV_2x1 (fld w 22 1) (fld w 16 4) (fld w 13 2) (fld w 5 5) (fld w 3 1) (fld w 0
        3)),
    (decode_FMLS_ZA_ZZV_2x1 (fld w 22 1) (fld w 16 4) (fld w 13 2) (fld w 5 5) (fld w 3 1) (fld w 0
        3)),
    (decode_FMLA_ZA_ZZW_4x4 (fld w 22 1) (fld w 18 3) (fld w 13 2) (fld w 7 3) (fld w 3 1) (fld w 0
        3)),
    (decode_FMLS_ZA_ZZW_4x4 (fld w 22 1) (fld w 18 3) (fld w 13 2) (fld w 7 3) (fld w 3 1) (fld w 0
        3)),
    (decode_FMLA_ZA_ZZV_4x1 (fld w 22 1) (fld w 16 4) (fld w 13 2) (fld w 5 5) (fld w 3 1) (fld w 0
        3)),
    (decode_FMLS_ZA_ZZV_4x1 (fld w 22 1) (fld w 16 4) (fld w 13 2) (fld w 5 5) (fld w 3 1) (fld w 0
        3)),
    (decode_FMLA_ZA_ZZi_S2xi (fld w 16 4) (fld w 13 2) (fld w 10 2) (fld w 6 4) (fld w 4 1) (fld w 0
        3)),
    (decode_FMLS_ZA_ZZi_S2xi (fld w 16 4) (fld w 13 2) (fld w 10 2) (fld w 6 4) (fld w 4 1) (fld w 0
        3)),
    (decode_FMLA_ZA_ZZi_D2xi (fld w 16 4) (fld w 13 2) (fld w 10 1) (fld w 6 4) (fld w 4 1) (fld w 0
        3)),
    (decode_FMLS_ZA_ZZi_D2xi (fld w 16 4) (fld w 13 2) (fld w 10 1) (fld w 6 4) (fld w 4 1) (fld w 0
        3)),
    (decode_FMLA_ZA_ZZi_S4xi (fld w 16 4) (fld w 13 2) (fld w 10 2) (fld w 7 3) (fld w 4 1) (fld w 0
        3))
  ]

noncomputable def entries {real : Type} [Sail.SailReal real] (pc : Int) (word : BitVec
    32) : List Arm :=
  routes.zipWith (fun r a => ⟨r, a⟩) (actions (real := real) pc word)

theorem entries_routes {real : Type} [Sail.SailReal real] (pc : Int) (word : BitVec 32) :
    (entries (real := real) pc word).map Arm.route = routes := by
  rfl

theorem exactSegment {real : Type} [Sail.SailReal real] (pc : Int) (word : BitVec 32) :
    __DecodeA64_SME__seg5 (real := real) pc word = runSegment word (entries (real :=
        real) pc word) := by
  unfold __DecodeA64_SME__seg5 entries routes actions
  simp (config := {decide := true}) only [List.zipWith, runSegment, fld, Guard.test,
    Sail.BitVec.extractLsb, BitVec.extractLsb, Sail.BitVec.castWidth_eq, Nat.reduceSub,
        Nat.reduceAdd,
    singletonSlice, BitVec.extractLsb'_eq_self, Bool.and_assoc, Bool.or_assoc] <;> rfl

end IsaWitness.ModelIface.Decode.Groups.SME.S05
