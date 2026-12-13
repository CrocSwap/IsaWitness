/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.SimdRouting

@[expose] public section

/-! Scratch probe: SVE segment 28 as a route table (D776). -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode.SimdRouting
set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.Groups.SVE.S28

def routes : List Route :=
  [
    ⟨.both (.slice 21 11 1060#11) (.slice 13 3 4#3), 2177⟩,
    ⟨.both (.slice 21 11 1568#11) (.slice 13 3 6#3), 2178⟩,
    ⟨.both (.slice 21 11 1572#11) (.slice 13 3 6#3), 2179⟩,
    ⟨.both (.slice 21 11 1576#11) (.slice 13 3 6#3), 2180⟩,
    ⟨.both (.slice 21 11 1580#11) (.slice 13 3 6#3), 2181⟩,
    ⟨.both (.slice 21 11 1568#11) (.slice 13 3 4#3), 2182⟩,
    ⟨.both (.slice 21 11 1572#11) (.slice 13 3 4#3), 2183⟩,
    ⟨.both (.slice 21 11 1576#11) (.slice 13 3 4#3), 2184⟩,
    ⟨.both (.slice 21 11 1826#11) (.slice 13 3 1#3), 2185⟩,
    ⟨.both (.slice 21 11 1830#11) (.slice 13 3 1#3), 2186⟩,
    ⟨.both (.slice 21 11 1834#11) (.slice 13 3 1#3), 2187⟩,
    ⟨.both (.slice 21 11 1824#11) (.slice 13 3 1#3), 2188⟩,
    ⟨.both (.slice 21 11 1828#11) (.slice 13 3 1#3), 2189⟩,
    ⟨.both (.slice 21 11 1832#11) (.slice 13 3 1#3), 2190⟩,
    ⟨.both (.slice 21 11 1836#11) (.slice 13 3 1#3), 2191⟩,
    ⟨.both (.slice 21 11 1568#11) (.slice 13 3 5#3), 2192⟩,
    ⟨.both (.slice 21 11 1825#11) (.slice 13 3 1#3), 2193⟩,
    ⟨.slice 11 21 38891#21, 2727⟩,
    ⟨.both (.slice 21 11 35#11) (.slice 11 5 11#5), 2728⟩,
    ⟨.both (.slice 21 11 33#11) (.slice 11 5 11#5), 2729⟩
  ]

noncomputable def actions (pc : Int) (w : BitVec 32) : List (SailM Unit) :=
  [
    (decode_LDNT1SH_Z_P_AR_S_x32_unscaled (fld w 23 2) (fld w 16 5) (fld w 13 1) (fld w 10 3) (fld w
        5 5) (fld w 0 5)),
    (decode_LDNT1B_Z_P_AR_D_64_unscaled (fld w 23 2) (fld w 16 5) (fld w 14 1) (fld w 10 3) (fld w 5
        5) (fld w 0 5)),
    (decode_LDNT1H_Z_P_AR_D_64_unscaled (fld w 23 2) (fld w 16 5) (fld w 14 1) (fld w 10 3) (fld w 5
        5) (fld w 0 5)),
    (decode_LDNT1W_Z_P_AR_D_64_unscaled (fld w 23 2) (fld w 16 5) (fld w 14 1) (fld w 10 3) (fld w 5
        5) (fld w 0 5)),
    (decode_LDNT1D_Z_P_AR_D_64_unscaled (fld w 23 2) (fld w 16 5) (fld w 14 1) (fld w 10 3) (fld w 5
        5) (fld w 0 5)),
    (decode_LDNT1SB_Z_P_AR_D_64_unscaled (fld w 23 2) (fld w 16 5) (fld w 14 1) (fld w 10 3) (fld w
        5 5) (fld w 0 5)),
    (decode_LDNT1SH_Z_P_AR_D_64_unscaled (fld w 23 2) (fld w 16 5) (fld w 14 1) (fld w 10 3) (fld w
        5 5) (fld w 0 5)),
    (decode_LDNT1SW_Z_P_AR_D_64_unscaled (fld w 23 2) (fld w 16 5) (fld w 14 1) (fld w 10 3) (fld w
        5 5) (fld w 0 5)),
    (decode_STNT1B_Z_P_AR_S_x32_unscaled (fld w 23 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0
        5)),
    (decode_STNT1H_Z_P_AR_S_x32_unscaled (fld w 23 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0
        5)),
    (decode_STNT1W_Z_P_AR_S_x32_unscaled (fld w 23 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0
        5)),
    (decode_STNT1B_Z_P_AR_D_64_unscaled (fld w 23 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0
        5)),
    (decode_STNT1H_Z_P_AR_D_64_unscaled (fld w 23 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0
        5)),
    (decode_STNT1W_Z_P_AR_D_64_unscaled (fld w 23 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0
        5)),
    (decode_STNT1D_Z_P_AR_D_64_unscaled (fld w 23 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0
        5)),
    (decode_LD1Q_Z_P_AR_D_64_unscaled (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_ST1Q_Z_P_AR_D_64_unscaled (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_RDSVL_R_I__ (fld w 5 6) (fld w 0 5)),
    (decode_ADDSPL_R_RI__ (fld w 16 5) (fld w 5 6) (fld w 0 5)),
    (decode_ADDSVL_R_RI__ (fld w 16 5) (fld w 5 6) (fld w 0 5))
  ]

noncomputable def entries (pc : Int) (word : BitVec 32) : List Arm :=
  routes.zipWith (fun r a => ⟨r, a⟩) (actions pc word)

theorem entries_routes (pc : Int) (word : BitVec 32) :
    (entries pc word).map Arm.route = routes := by
  rfl

theorem exactSegment (pc : Int) (word : BitVec 32) :
    __DecodeA64_SVE__seg28 pc word = runTerminal word (entries pc word) := by
  unfold __DecodeA64_SVE__seg28 entries routes actions
  simp (config := {decide := true}) only [List.zipWith, runTerminal, terminalFallback, fld,
      Guard.test,
    Sail.BitVec.extractLsb, BitVec.extractLsb, Sail.BitVec.castWidth_eq, Nat.reduceSub,
        Nat.reduceAdd,
    singletonSlice, BitVec.extractLsb'_eq_self, Bool.and_assoc, Bool.or_assoc] <;> rfl

end IsaWitness.ModelIface.Decode.Groups.SVE.S28
