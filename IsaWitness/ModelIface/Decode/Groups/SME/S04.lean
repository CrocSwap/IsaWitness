/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.SimdRouting

@[expose] public section

/-! Scratch probe: SME segment 4 as a route table (D776). -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode.SimdRouting
set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.Groups.SME.S04

def routes : List Route :=
  [
    ⟨.both (.slice 21 11 1288#11) (.both (.slice 13 3 6#3) (.slice 2 2 2#2)), 2343⟩,
    ⟨.both (.slice 21 11 1288#11) (.both (.slice 13 3 7#3) (.slice 2 2 2#2)), 2344⟩,
    ⟨.both (.slice 21 11 1289#11) (.both (.slice 13 3 0#3) (.slice 3 1 0#1)), 2345⟩,
    ⟨.both (.slice 21 11 1289#11) (.both (.slice 13 3 1#3) (.slice 3 1 0#1)), 2346⟩,
    ⟨.both (.slice 21 11 1289#11) (.both (.slice 13 3 2#3) (.slice 3 1 0#1)), 2347⟩,
    ⟨.both (.slice 21 11 1289#11) (.both (.slice 13 3 3#3) (.slice 3 1 0#1)), 2348⟩,
    ⟨.both (.slice 21 11 1289#11) (.both (.slice 13 3 4#3) (.slice 2 2 0#2)), 2349⟩,
    ⟨.both (.slice 21 11 1289#11) (.both (.slice 13 3 5#3) (.slice 2 2 0#2)), 2350⟩,
    ⟨.both (.slice 21 11 1289#11) (.both (.slice 13 3 6#3) (.slice 2 2 0#2)), 2351⟩,
    ⟨.both (.slice 21 11 1289#11) (.both (.slice 13 3 7#3) (.slice 2 2 0#2)), 2352⟩,
    ⟨.both (.slice 21 11 1289#11) (.both (.slice 13 3 0#3) (.slice 3 1 1#1)), 2353⟩,
    ⟨.both (.slice 21 11 1289#11) (.both (.slice 13 3 1#3) (.slice 3 1 1#1)), 2354⟩,
    ⟨.both (.slice 21 11 1289#11) (.both (.slice 13 3 2#3) (.slice 3 1 1#1)), 2355⟩,
    ⟨.both (.slice 21 11 1289#11) (.both (.slice 13 3 3#3) (.slice 3 1 1#1)), 2356⟩,
    ⟨.both (.slice 21 11 1289#11) (.both (.slice 13 3 4#3) (.slice 2 2 2#2)), 2357⟩,
    ⟨.both (.slice 21 11 1289#11) (.both (.slice 13 3 5#3) (.slice 2 2 2#2)), 2358⟩,
    ⟨.both (.slice 21 11 1289#11) (.both (.slice 13 3 6#3) (.slice 2 2 2#2)), 2359⟩,
    ⟨.both (.slice 21 11 1289#11) (.both (.slice 13 3 7#3) (.slice 2 2 2#2)), 2360⟩,
    ⟨.both (.slice 20 12 2580#12) (.both (.slice 13 3 0#3) (.slice 3 1 0#1)), 2361⟩,
    ⟨.both (.slice 20 12 2580#12) (.both (.slice 13 3 1#3) (.slice 3 1 0#1)), 2362⟩,
    ⟨.both (.slice 20 12 2580#12) (.both (.slice 13 3 2#3) (.slice 3 1 0#1)), 2363⟩,
    ⟨.both (.slice 20 12 2580#12) (.both (.slice 13 3 3#3) (.slice 3 1 0#1)), 2364⟩,
    ⟨.both (.slice 20 12 2580#12) (.both (.slice 13 3 0#3) (.slice 3 1 1#1)), 2365⟩,
    ⟨.both (.slice 20 12 2580#12) (.both (.slice 13 3 1#3) (.slice 3 1 1#1)), 2366⟩,
    ⟨.both (.slice 20 12 2580#12) (.both (.slice 13 3 2#3) (.slice 3 1 1#1)), 2367⟩,
    ⟨.both (.slice 20 12 2580#12) (.both (.slice 13 3 3#3) (.slice 3 1 1#1)), 2368⟩,
    ⟨.both (.slice 20 12 2580#12) (.both (.slice 13 3 4#3) (.slice 2 2 0#2)), 2369⟩,
    ⟨.both (.slice 20 12 2580#12) (.both (.slice 13 3 5#3) (.slice 2 2 0#2)), 2370⟩,
    ⟨.both (.slice 20 12 2580#12) (.both (.slice 13 3 6#3) (.slice 2 2 0#2)), 2371⟩,
    ⟨.both (.slice 20 12 2580#12) (.both (.slice 13 3 7#3) (.slice 2 2 0#2)), 2372⟩,
    ⟨.both (.slice 20 12 2580#12) (.both (.slice 13 3 4#3) (.slice 2 2 2#2)), 2373⟩,
    ⟨.both (.slice 20 12 2580#12) (.both (.slice 13 3 5#3) (.slice 2 2 2#2)), 2374⟩,
    ⟨.both (.slice 20 12 2580#12) (.both (.slice 13 3 6#3) (.slice 2 2 2#2)), 2375⟩,
    ⟨.both (.slice 20 12 2580#12) (.both (.slice 13 3 7#3) (.slice 2 2 2#2)), 2376⟩
  ]

noncomputable def actions (pc : Int) (w : BitVec 32) : List (SailM Unit) :=
  [
    (decode_LDNT1W_MZx_P_BR_4x4 (fld w 16 5) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld
        w 3 1) (fld w 0 2)),
    (decode_LDNT1D_MZx_P_BR_4x4 (fld w 16 5) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld
        w 3 1) (fld w 0 2)),
    (decode_ST1B_MZx_P_BR_2x8 (fld w 16 5) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld w
        3 1) (fld w 0 3)),
    (decode_ST1H_MZx_P_BR_2x8 (fld w 16 5) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld w
        3 1) (fld w 0 3)),
    (decode_ST1W_MZx_P_BR_2x8 (fld w 16 5) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld w
        3 1) (fld w 0 3)),
    (decode_ST1D_MZx_P_BR_2x8 (fld w 16 5) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld w
        3 1) (fld w 0 3)),
    (decode_ST1B_MZx_P_BR_4x4 (fld w 16 5) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld w
        3 1) (fld w 0 2)),
    (decode_ST1H_MZx_P_BR_4x4 (fld w 16 5) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld w
        3 1) (fld w 0 2)),
    (decode_ST1W_MZx_P_BR_4x4 (fld w 16 5) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld w
        3 1) (fld w 0 2)),
    (decode_ST1D_MZx_P_BR_4x4 (fld w 16 5) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld w
        3 1) (fld w 0 2)),
    (decode_STNT1B_MZx_P_BR_2x8 (fld w 16 5) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld
        w 3 1) (fld w 0 3)),
    (decode_STNT1H_MZx_P_BR_2x8 (fld w 16 5) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld
        w 3 1) (fld w 0 3)),
    (decode_STNT1W_MZx_P_BR_2x8 (fld w 16 5) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld
        w 3 1) (fld w 0 3)),
    (decode_STNT1D_MZx_P_BR_2x8 (fld w 16 5) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld
        w 3 1) (fld w 0 3)),
    (decode_STNT1B_MZx_P_BR_4x4 (fld w 16 5) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld
        w 3 1) (fld w 0 2)),
    (decode_STNT1H_MZx_P_BR_4x4 (fld w 16 5) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld
        w 3 1) (fld w 0 2)),
    (decode_STNT1W_MZx_P_BR_4x4 (fld w 16 5) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld
        w 3 1) (fld w 0 2)),
    (decode_STNT1D_MZx_P_BR_4x4 (fld w 16 5) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld
        w 3 1) (fld w 0 2)),
    (decode_LD1B_MZx_P_BI_2x8 (fld w 16 4) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld w
        3 1) (fld w 0 3)),
    (decode_LD1H_MZx_P_BI_2x8 (fld w 16 4) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld w
        3 1) (fld w 0 3)),
    (decode_LD1W_MZx_P_BI_2x8 (fld w 16 4) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld w
        3 1) (fld w 0 3)),
    (decode_LD1D_MZx_P_BI_2x8 (fld w 16 4) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld w
        3 1) (fld w 0 3)),
    (decode_LDNT1B_MZx_P_BI_2x8 (fld w 16 4) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld
        w 3 1) (fld w 0 3)),
    (decode_LDNT1H_MZx_P_BI_2x8 (fld w 16 4) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld
        w 3 1) (fld w 0 3)),
    (decode_LDNT1W_MZx_P_BI_2x8 (fld w 16 4) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld
        w 3 1) (fld w 0 3)),
    (decode_LDNT1D_MZx_P_BI_2x8 (fld w 16 4) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld
        w 3 1) (fld w 0 3)),
    (decode_LD1B_MZx_P_BI_4x4 (fld w 16 4) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld w
        3 1) (fld w 0 2)),
    (decode_LD1H_MZx_P_BI_4x4 (fld w 16 4) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld w
        3 1) (fld w 0 2)),
    (decode_LD1W_MZx_P_BI_4x4 (fld w 16 4) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld w
        3 1) (fld w 0 2)),
    (decode_LD1D_MZx_P_BI_4x4 (fld w 16 4) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld w
        3 1) (fld w 0 2)),
    (decode_LDNT1B_MZx_P_BI_4x4 (fld w 16 4) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld
        w 3 1) (fld w 0 2)),
    (decode_LDNT1H_MZx_P_BI_4x4 (fld w 16 4) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld
        w 3 1) (fld w 0 2)),
    (decode_LDNT1W_MZx_P_BI_4x4 (fld w 16 4) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld
        w 3 1) (fld w 0 2)),
    (decode_LDNT1D_MZx_P_BI_4x4 (fld w 16 4) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld
        w 3 1) (fld w 0 2))
  ]

noncomputable def entries (pc : Int) (word : BitVec 32) : List Arm :=
  routes.zipWith (fun r a => ⟨r, a⟩) (actions pc word)

theorem entries_routes (pc : Int) (word : BitVec 32) :
    (entries pc word).map Arm.route = routes := by
  rfl

theorem exactSegment (pc : Int) (word : BitVec 32) :
    __DecodeA64_SME__seg4 pc word = runSegment word (entries pc word) := by
  unfold __DecodeA64_SME__seg4 entries routes actions
  simp (config := {decide := true}) only [List.zipWith, runSegment, fld, Guard.test,
    Sail.BitVec.extractLsb, BitVec.extractLsb, Sail.BitVec.castWidth_eq, Nat.reduceSub,
        Nat.reduceAdd,
    singletonSlice, BitVec.extractLsb'_eq_self, Bool.and_assoc, Bool.or_assoc] <;> rfl

end IsaWitness.ModelIface.Decode.Groups.SME.S04
