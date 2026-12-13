/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.SimdRouting

@[expose] public section

/-! Scratch probe: SME segment 0 as a route table (D776). -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode.SimdRouting
set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.Groups.SME.S00

def routes : List Route :=
  [
    ⟨.both (.slice 21 11 1280#11) (.both (.slice 13 3 0#3) (.slice 0 1 0#1)), 2194⟩,
    ⟨.both (.slice 21 11 1280#11) (.both (.slice 13 3 1#3) (.slice 0 1 0#1)), 2195⟩,
    ⟨.both (.slice 21 11 1280#11) (.both (.slice 13 3 2#3) (.slice 0 1 0#1)), 2196⟩,
    ⟨.both (.slice 21 11 1280#11) (.both (.slice 13 3 3#3) (.slice 0 1 0#1)), 2197⟩,
    ⟨.both (.slice 21 11 1280#11) (.both (.slice 13 3 4#3) (.slice 0 2 0#2)), 2198⟩,
    ⟨.both (.slice 21 11 1280#11) (.both (.slice 13 3 5#3) (.slice 0 2 0#2)), 2199⟩,
    ⟨.both (.slice 21 11 1280#11) (.both (.slice 13 3 6#3) (.slice 0 2 0#2)), 2200⟩,
    ⟨.both (.slice 21 11 1280#11) (.both (.slice 13 3 7#3) (.slice 0 2 0#2)), 2201⟩,
    ⟨.both (.slice 21 11 1280#11) (.both (.slice 13 3 0#3) (.slice 0 1 1#1)), 2202⟩,
    ⟨.both (.slice 21 11 1280#11) (.both (.slice 13 3 1#3) (.slice 0 1 1#1)), 2203⟩,
    ⟨.both (.slice 21 11 1280#11) (.both (.slice 13 3 2#3) (.slice 0 1 1#1)), 2204⟩,
    ⟨.both (.slice 21 11 1280#11) (.both (.slice 13 3 3#3) (.slice 0 1 1#1)), 2205⟩,
    ⟨.both (.slice 21 11 1280#11) (.both (.slice 13 3 4#3) (.slice 0 2 1#2)), 2206⟩,
    ⟨.both (.slice 21 11 1280#11) (.both (.slice 13 3 5#3) (.slice 0 2 1#2)), 2207⟩,
    ⟨.both (.slice 21 11 1280#11) (.both (.slice 13 3 6#3) (.slice 0 2 1#2)), 2208⟩,
    ⟨.both (.slice 21 11 1280#11) (.both (.slice 13 3 7#3) (.slice 0 2 1#2)), 2209⟩,
    ⟨.both (.slice 21 11 1281#11) (.both (.slice 13 3 0#3) (.slice 0 1 0#1)), 2210⟩,
    ⟨.both (.slice 21 11 1281#11) (.both (.slice 13 3 1#3) (.slice 0 1 0#1)), 2211⟩,
    ⟨.both (.slice 21 11 1281#11) (.both (.slice 13 3 2#3) (.slice 0 1 0#1)), 2212⟩,
    ⟨.both (.slice 21 11 1281#11) (.both (.slice 13 3 3#3) (.slice 0 1 0#1)), 2213⟩,
    ⟨.both (.slice 21 11 1281#11) (.both (.slice 13 3 4#3) (.slice 0 2 0#2)), 2214⟩,
    ⟨.both (.slice 21 11 1281#11) (.both (.slice 13 3 5#3) (.slice 0 2 0#2)), 2215⟩,
    ⟨.both (.slice 21 11 1281#11) (.both (.slice 13 3 6#3) (.slice 0 2 0#2)), 2216⟩,
    ⟨.both (.slice 21 11 1281#11) (.both (.slice 13 3 7#3) (.slice 0 2 0#2)), 2217⟩,
    ⟨.both (.slice 21 11 1281#11) (.both (.slice 13 3 0#3) (.slice 0 1 1#1)), 2218⟩,
    ⟨.both (.slice 21 11 1281#11) (.both (.slice 13 3 1#3) (.slice 0 1 1#1)), 2219⟩,
    ⟨.both (.slice 21 11 1281#11) (.both (.slice 13 3 2#3) (.slice 0 1 1#1)), 2220⟩,
    ⟨.both (.slice 21 11 1281#11) (.both (.slice 13 3 3#3) (.slice 0 1 1#1)), 2221⟩,
    ⟨.both (.slice 21 11 1281#11) (.both (.slice 13 3 4#3) (.slice 0 2 1#2)), 2222⟩,
    ⟨.both (.slice 21 11 1281#11) (.both (.slice 13 3 5#3) (.slice 0 2 1#2)), 2223⟩,
    ⟨.both (.slice 21 11 1281#11) (.both (.slice 13 3 6#3) (.slice 0 2 1#2)), 2224⟩,
    ⟨.both (.slice 21 11 1281#11) (.both (.slice 13 3 7#3) (.slice 0 2 1#2)), 2225⟩,
    ⟨.both (.slice 20 12 2564#12) (.both (.slice 13 3 0#3) (.slice 0 1 0#1)), 2226⟩,
    ⟨.both (.slice 20 12 2564#12) (.both (.slice 13 3 1#3) (.slice 0 1 0#1)), 2227⟩,
    ⟨.both (.slice 20 12 2564#12) (.both (.slice 13 3 2#3) (.slice 0 1 0#1)), 2228⟩,
    ⟨.both (.slice 20 12 2564#12) (.both (.slice 13 3 3#3) (.slice 0 1 0#1)), 2229⟩,
    ⟨.both (.slice 20 12 2564#12) (.both (.slice 13 3 4#3) (.slice 0 2 0#2)), 2230⟩
  ]

noncomputable def actions (pc : Int) (w : BitVec 32) : List (SailM Unit) :=
  [
    (decode_LD1B_MZ_P_BR_2 (fld w 16 5) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 1 4) (fld w 0
        1)),
    (decode_LD1H_MZ_P_BR_2 (fld w 16 5) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 1 4) (fld w 0
        1)),
    (decode_LD1W_MZ_P_BR_2 (fld w 16 5) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 1 4) (fld w 0
        1)),
    (decode_LD1D_MZ_P_BR_2 (fld w 16 5) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 1 4) (fld w 0
        1)),
    (decode_LD1B_MZ_P_BR_4 (fld w 16 5) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 2 3) (fld w 0
        1)),
    (decode_LD1H_MZ_P_BR_4 (fld w 16 5) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 2 3) (fld w 0
        1)),
    (decode_LD1W_MZ_P_BR_4 (fld w 16 5) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 2 3) (fld w 0
        1)),
    (decode_LD1D_MZ_P_BR_4 (fld w 16 5) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 2 3) (fld w 0
        1)),
    (decode_LDNT1B_MZ_P_BR_2 (fld w 16 5) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 1 4) (fld w 0
        1)),
    (decode_LDNT1H_MZ_P_BR_2 (fld w 16 5) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 1 4) (fld w 0
        1)),
    (decode_LDNT1W_MZ_P_BR_2 (fld w 16 5) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 1 4) (fld w 0
        1)),
    (decode_LDNT1D_MZ_P_BR_2 (fld w 16 5) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 1 4) (fld w 0
        1)),
    (decode_LDNT1B_MZ_P_BR_4 (fld w 16 5) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 2 3) (fld w 0
        1)),
    (decode_LDNT1H_MZ_P_BR_4 (fld w 16 5) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 2 3) (fld w 0
        1)),
    (decode_LDNT1W_MZ_P_BR_4 (fld w 16 5) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 2 3) (fld w 0
        1)),
    (decode_LDNT1D_MZ_P_BR_4 (fld w 16 5) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 2 3) (fld w 0
        1)),
    (decode_ST1B_MZ_P_BR_2 (fld w 16 5) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 1 4) (fld w 0
        1)),
    (decode_ST1H_MZ_P_BR_2 (fld w 16 5) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 1 4) (fld w 0
        1)),
    (decode_ST1W_MZ_P_BR_2 (fld w 16 5) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 1 4) (fld w 0
        1)),
    (decode_ST1D_MZ_P_BR_2 (fld w 16 5) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 1 4) (fld w 0
        1)),
    (decode_ST1B_MZ_P_BR_4 (fld w 16 5) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 2 3) (fld w 0
        1)),
    (decode_ST1H_MZ_P_BR_4 (fld w 16 5) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 2 3) (fld w 0
        1)),
    (decode_ST1W_MZ_P_BR_4 (fld w 16 5) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 2 3) (fld w 0
        1)),
    (decode_ST1D_MZ_P_BR_4 (fld w 16 5) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 2 3) (fld w 0
        1)),
    (decode_STNT1B_MZ_P_BR_2 (fld w 16 5) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 1 4) (fld w 0
        1)),
    (decode_STNT1H_MZ_P_BR_2 (fld w 16 5) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 1 4) (fld w 0
        1)),
    (decode_STNT1W_MZ_P_BR_2 (fld w 16 5) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 1 4) (fld w 0
        1)),
    (decode_STNT1D_MZ_P_BR_2 (fld w 16 5) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 1 4) (fld w 0
        1)),
    (decode_STNT1B_MZ_P_BR_4 (fld w 16 5) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 2 3) (fld w 0
        1)),
    (decode_STNT1H_MZ_P_BR_4 (fld w 16 5) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 2 3) (fld w 0
        1)),
    (decode_STNT1W_MZ_P_BR_4 (fld w 16 5) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 2 3) (fld w 0
        1)),
    (decode_STNT1D_MZ_P_BR_4 (fld w 16 5) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 2 3) (fld w 0
        1)),
    (decode_LD1B_MZ_P_BI_2 (fld w 16 4) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 1 4) (fld w 0
        1)),
    (decode_LD1H_MZ_P_BI_2 (fld w 16 4) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 1 4) (fld w 0
        1)),
    (decode_LD1W_MZ_P_BI_2 (fld w 16 4) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 1 4) (fld w 0
        1)),
    (decode_LD1D_MZ_P_BI_2 (fld w 16 4) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 1 4) (fld w 0
        1)),
    (decode_LD1B_MZ_P_BI_4 (fld w 16 4) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 2 3) (fld w 0
        1))
  ]

noncomputable def entries (pc : Int) (word : BitVec 32) : List Arm :=
  routes.zipWith (fun r a => ⟨r, a⟩) (actions pc word)

theorem entries_routes (pc : Int) (word : BitVec 32) :
    (entries pc word).map Arm.route = routes := by
  rfl

theorem exactSegment (pc : Int) (word : BitVec 32) :
    __DecodeA64_SME__seg0 pc word = runSegment word (entries pc word) := by
  unfold __DecodeA64_SME__seg0 entries routes actions
  simp (config := {decide := true}) only [List.zipWith, runSegment, fld, Guard.test,
    Sail.BitVec.extractLsb, BitVec.extractLsb, Sail.BitVec.castWidth_eq, Nat.reduceSub,
        Nat.reduceAdd,
    singletonSlice, BitVec.extractLsb'_eq_self, Bool.and_assoc, Bool.or_assoc] <;> rfl

end IsaWitness.ModelIface.Decode.Groups.SME.S00
