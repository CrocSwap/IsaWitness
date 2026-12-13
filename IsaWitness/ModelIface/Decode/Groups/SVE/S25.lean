/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.SimdRouting

@[expose] public section

/-! Scratch probe: SVE segment 25 as a route table (D776). -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode.SimdRouting
set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.Groups.SVE.S25

def routes : List Route :=
  [
    ⟨.both (.slice 21 11 1580#11) (.both (.slice 13 3 7#3) (.slice 4 1 0#1)), 2052⟩,
    ⟨.both (.slice 21 11 1569#11) (.slice 13 3 6#3), 2053⟩,
    ⟨.both (.slice 21 11 1569#11) (.slice 13 3 4#3), 2054⟩,
    ⟨.both (.slice 21 11 1569#11) (.slice 13 3 7#3), 2055⟩,
    ⟨.both (.slice 21 11 1569#11) (.slice 13 3 5#3), 2056⟩,
    ⟨.both (.slice 21 11 1573#11) (.slice 13 3 6#3), 2057⟩,
    ⟨.both (.slice 21 11 1573#11) (.slice 13 3 4#3), 2058⟩,
    ⟨.both (.slice 21 11 1573#11) (.slice 13 3 7#3), 2059⟩,
    ⟨.both (.slice 21 11 1573#11) (.slice 13 3 5#3), 2060⟩,
    ⟨.both (.slice 21 11 1577#11) (.slice 13 3 6#3), 2061⟩,
    ⟨.both (.slice 21 11 1577#11) (.slice 13 3 4#3), 2062⟩,
    ⟨.both (.slice 21 11 1577#11) (.slice 13 3 7#3), 2063⟩,
    ⟨.both (.slice 21 11 1577#11) (.slice 13 3 5#3), 2064⟩,
    ⟨.both (.slice 21 11 1581#11) (.slice 13 3 6#3), 2065⟩,
    ⟨.both (.slice 21 11 1581#11) (.slice 13 3 7#3), 2066⟩,
    ⟨.both (.slice 21 11 1570#11) (.slice 13 3 6#3), 2067⟩,
    ⟨.both (.slice 21 11 1570#11) (.slice 13 3 4#3), 2068⟩,
    ⟨.both (.slice 21 11 1570#11) (.slice 13 3 7#3), 2069⟩,
    ⟨.both (.slice 21 11 1570#11) (.slice 13 3 5#3), 2070⟩,
    ⟨.both (.slice 21 11 1574#11) (.slice 13 3 6#3), 2071⟩,
    ⟨.both (.slice 21 11 1574#11) (.slice 13 3 4#3), 2072⟩,
    ⟨.both (.slice 21 11 1574#11) (.slice 13 3 7#3), 2073⟩,
    ⟨.both (.slice 21 11 1574#11) (.slice 13 3 5#3), 2074⟩,
    ⟨.both (.slice 21 11 1578#11) (.slice 13 3 6#3), 2075⟩,
    ⟨.both (.slice 21 11 1578#11) (.slice 13 3 4#3), 2076⟩,
    ⟨.both (.slice 21 11 1578#11) (.slice 13 3 7#3), 2077⟩,
    ⟨.both (.slice 21 11 1578#11) (.slice 13 3 5#3), 2078⟩,
    ⟨.both (.slice 21 11 1582#11) (.slice 13 3 6#3), 2079⟩,
    ⟨.both (.slice 21 11 1582#11) (.slice 13 3 7#3), 2080⟩,
    ⟨.both (.slice 21 11 1571#11) (.both (.slice 13 3 4#3) (.slice 4 1 0#1)), 2081⟩,
    ⟨.both (.slice 21 11 1571#11) (.both (.slice 13 3 5#3) (.slice 4 1 0#1)), 2082⟩,
    ⟨.both (.slice 21 11 1571#11) (.both (.slice 13 3 6#3) (.slice 4 1 0#1)), 2083⟩,
    ⟨.both (.slice 21 11 1571#11) (.both (.slice 13 3 7#3) (.slice 4 1 0#1)), 2084⟩,
    ⟨.both (.slice 21 11 1575#11) (.slice 13 3 6#3), 2085⟩,
    ⟨.both (.slice 21 11 1575#11) (.slice 13 3 4#3), 2086⟩,
    ⟨.both (.slice 21 11 1575#11) (.slice 13 3 7#3), 2087⟩,
    ⟨.both (.slice 21 11 1575#11) (.slice 13 3 5#3), 2088⟩,
    ⟨.both (.slice 21 11 1579#11) (.slice 13 3 6#3), 2089⟩
  ]

noncomputable def actions (pc : Int) (w : BitVec 32) : List (SailM Unit) :=
  [
    (decode_PRFD_I_P_AI_D (fld w 23 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 4)),
    (decode_LD1B_Z_P_AI_D (fld w 23 2) (fld w 16 5) (fld w 14 1) (fld w 13 1) (fld w 10 3) (fld w 5
        5) (fld w 0 5)),
    (decode_LD1SB_Z_P_AI_D (fld w 23 2) (fld w 16 5) (fld w 14 1) (fld w 13 1) (fld w 10 3) (fld w 5
        5) (fld w 0 5)),
    (decode_LDFF1B_Z_P_AI_D (fld w 23 2) (fld w 16 5) (fld w 14 1) (fld w 13 1) (fld w 10 3) (fld w
        5 5) (fld w 0 5)),
    (decode_LDFF1SB_Z_P_AI_D (fld w 23 2) (fld w 16 5) (fld w 14 1) (fld w 13 1) (fld w 10 3) (fld w
        5 5) (fld w 0 5)),
    (decode_LD1H_Z_P_AI_D (fld w 23 2) (fld w 16 5) (fld w 14 1) (fld w 13 1) (fld w 10 3) (fld w 5
        5) (fld w 0 5)),
    (decode_LD1SH_Z_P_AI_D (fld w 23 2) (fld w 16 5) (fld w 14 1) (fld w 13 1) (fld w 10 3) (fld w 5
        5) (fld w 0 5)),
    (decode_LDFF1H_Z_P_AI_D (fld w 23 2) (fld w 16 5) (fld w 14 1) (fld w 13 1) (fld w 10 3) (fld w
        5 5) (fld w 0 5)),
    (decode_LDFF1SH_Z_P_AI_D (fld w 23 2) (fld w 16 5) (fld w 14 1) (fld w 13 1) (fld w 10 3) (fld w
        5 5) (fld w 0 5)),
    (decode_LD1W_Z_P_AI_D (fld w 23 2) (fld w 16 5) (fld w 14 1) (fld w 13 1) (fld w 10 3) (fld w 5
        5) (fld w 0 5)),
    (decode_LD1SW_Z_P_AI_D (fld w 23 2) (fld w 16 5) (fld w 14 1) (fld w 13 1) (fld w 10 3) (fld w 5
        5) (fld w 0 5)),
    (decode_LDFF1W_Z_P_AI_D (fld w 23 2) (fld w 16 5) (fld w 14 1) (fld w 13 1) (fld w 10 3) (fld w
        5 5) (fld w 0 5)),
    (decode_LDFF1SW_Z_P_AI_D (fld w 23 2) (fld w 16 5) (fld w 14 1) (fld w 13 1) (fld w 10 3) (fld w
        5 5) (fld w 0 5)),
    (decode_LD1D_Z_P_AI_D (fld w 23 2) (fld w 16 5) (fld w 14 1) (fld w 13 1) (fld w 10 3) (fld w 5
        5) (fld w 0 5)),
    (decode_LDFF1D_Z_P_AI_D (fld w 23 2) (fld w 16 5) (fld w 14 1) (fld w 13 1) (fld w 10 3) (fld w
        5 5) (fld w 0 5)),
    (decode_LD1B_Z_P_BZ_D_64_unscaled (fld w 23 2) (fld w 16 5) (fld w 14 1) (fld w 13 1) (fld w 10
        3) (fld w 5 5) (fld w 0 5)),
    (decode_LD1SB_Z_P_BZ_D_64_unscaled (fld w 23 2) (fld w 16 5) (fld w 14 1) (fld w 13 1) (fld w 10
        3) (fld w 5 5) (fld w 0 5)),
    (decode_LDFF1B_Z_P_BZ_D_64_unscaled (fld w 23 2) (fld w 16 5) (fld w 14 1) (fld w 13 1) (fld w
        10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LDFF1SB_Z_P_BZ_D_64_unscaled (fld w 23 2) (fld w 16 5) (fld w 14 1) (fld w 13 1) (fld w
        10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LD1H_Z_P_BZ_D_64_unscaled (fld w 23 2) (fld w 16 5) (fld w 14 1) (fld w 13 1) (fld w 10
        3) (fld w 5 5) (fld w 0 5)),
    (decode_LD1SH_Z_P_BZ_D_64_unscaled (fld w 23 2) (fld w 16 5) (fld w 14 1) (fld w 13 1) (fld w 10
        3) (fld w 5 5) (fld w 0 5)),
    (decode_LDFF1H_Z_P_BZ_D_64_unscaled (fld w 23 2) (fld w 16 5) (fld w 14 1) (fld w 13 1) (fld w
        10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LDFF1SH_Z_P_BZ_D_64_unscaled (fld w 23 2) (fld w 16 5) (fld w 14 1) (fld w 13 1) (fld w
        10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LD1W_Z_P_BZ_D_64_unscaled (fld w 23 2) (fld w 16 5) (fld w 14 1) (fld w 13 1) (fld w 10
        3) (fld w 5 5) (fld w 0 5)),
    (decode_LD1SW_Z_P_BZ_D_64_unscaled (fld w 23 2) (fld w 16 5) (fld w 14 1) (fld w 13 1) (fld w 10
        3) (fld w 5 5) (fld w 0 5)),
    (decode_LDFF1W_Z_P_BZ_D_64_unscaled (fld w 23 2) (fld w 16 5) (fld w 14 1) (fld w 13 1) (fld w
        10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LDFF1SW_Z_P_BZ_D_64_unscaled (fld w 23 2) (fld w 16 5) (fld w 14 1) (fld w 13 1) (fld w
        10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LD1D_Z_P_BZ_D_64_unscaled (fld w 23 2) (fld w 16 5) (fld w 14 1) (fld w 13 1) (fld w 10
        3) (fld w 5 5) (fld w 0 5)),
    (decode_LDFF1D_Z_P_BZ_D_64_unscaled (fld w 23 2) (fld w 16 5) (fld w 14 1) (fld w 13 1) (fld w
        10 3) (fld w 5 5) (fld w 0 5)),
    (decode_PRFB_I_P_BZ_D_64_scaled (fld w 16 5) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 0 4)),
    (decode_PRFH_I_P_BZ_D_64_scaled (fld w 16 5) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 0 4)),
    (decode_PRFW_I_P_BZ_D_64_scaled (fld w 16 5) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 0 4)),
    (decode_PRFD_I_P_BZ_D_64_scaled (fld w 16 5) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 0 4)),
    (decode_LD1H_Z_P_BZ_D_64_scaled (fld w 16 5) (fld w 14 1) (fld w 13 1) (fld w 10 3) (fld w 5
        5) (fld w 0 5)),
    (decode_LD1SH_Z_P_BZ_D_64_scaled (fld w 16 5) (fld w 14 1) (fld w 13 1) (fld w 10 3) (fld w 5
        5) (fld w 0 5)),
    (decode_LDFF1H_Z_P_BZ_D_64_scaled (fld w 16 5) (fld w 14 1) (fld w 13 1) (fld w 10 3) (fld w 5
        5) (fld w 0 5)),
    (decode_LDFF1SH_Z_P_BZ_D_64_scaled (fld w 16 5) (fld w 14 1) (fld w 13 1) (fld w 10 3) (fld w 5
        5) (fld w 0 5)),
    (decode_LD1W_Z_P_BZ_D_64_scaled (fld w 16 5) (fld w 14 1) (fld w 13 1) (fld w 10 3) (fld w 5
        5) (fld w 0 5))
  ]

noncomputable def entries (pc : Int) (word : BitVec 32) : List Arm :=
  routes.zipWith (fun r a => ⟨r, a⟩) (actions pc word)

theorem entries_routes (pc : Int) (word : BitVec 32) :
    (entries pc word).map Arm.route = routes := by
  rfl

theorem exactSegment (pc : Int) (word : BitVec 32) :
    __DecodeA64_SVE__seg25 pc word = runSegment word (entries pc word) := by
  unfold __DecodeA64_SVE__seg25 entries routes actions
  simp (config := {decide := true}) only [List.zipWith, runSegment, fld, Guard.test,
    Sail.BitVec.extractLsb, BitVec.extractLsb, Sail.BitVec.castWidth_eq, Nat.reduceSub,
        Nat.reduceAdd,
    singletonSlice, BitVec.extractLsb'_eq_self, Bool.and_assoc, Bool.or_assoc] <;> rfl

end IsaWitness.ModelIface.Decode.Groups.SVE.S25
