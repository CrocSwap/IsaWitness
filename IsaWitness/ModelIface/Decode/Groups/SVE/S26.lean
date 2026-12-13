/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.SimdRouting

@[expose] public section

/-! Scratch probe: SVE segment 26 as a route table (D776). -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode.SimdRouting
set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.Groups.SVE.S26

def routes : List Route :=
  [
    ⟨.both (.slice 21 11 1579#11) (.slice 13 3 4#3), 2090⟩,
    ⟨.both (.slice 21 11 1579#11) (.slice 13 3 7#3), 2091⟩,
    ⟨.both (.slice 21 11 1579#11) (.slice 13 3 5#3), 2092⟩,
    ⟨.both (.slice 21 11 1583#11) (.slice 13 3 6#3), 2093⟩,
    ⟨.both (.slice 21 11 1583#11) (.slice 13 3 7#3), 2094⟩,
    ⟨.both (.slice 23 9 456#9) (.slice 13 3 2#3), 2095⟩,
    ⟨.both (.slice 23 9 457#9) (.slice 13 3 2#3), 2096⟩,
    ⟨.both (.slice 22 10 917#10) (.slice 13 3 2#3), 2097⟩,
    ⟨.both (.slice 21 11 1839#11) (.slice 13 3 2#3), 2098⟩,
    ⟨.both (.slice 21 11 1832#11) (.slice 13 3 2#3), 2099⟩,
    ⟨.both (.slice 21 11 1838#11) (.slice 13 3 2#3), 2100⟩,
    ⟨.both (.slice 22 10 918#10) (.both (.slice 13 3 0#3) (.slice 4 1 0#1)), 2101⟩,
    ⟨.both (.slice 22 10 918#10) (.slice 13 3 2#3), 2102⟩,
    ⟨.both (.slice 21 11 1824#11) (.slice 13 3 3#3), 2103⟩,
    ⟨.both (.slice 21 11 1828#11) (.slice 13 3 3#3), 2104⟩,
    ⟨.both (.slice 21 11 1832#11) (.slice 13 3 3#3), 2105⟩,
    ⟨.both (.slice 21 11 1836#11) (.slice 13 3 3#3), 2106⟩,
    ⟨.both (.slice 21 11 1825#11) (.slice 13 3 3#3), 2107⟩,
    ⟨.both (.slice 21 11 1829#11) (.slice 13 3 3#3), 2108⟩,
    ⟨.both (.slice 21 11 1833#11) (.slice 13 3 3#3), 2109⟩,
    ⟨.both (.slice 21 11 1837#11) (.slice 13 3 3#3), 2110⟩,
    ⟨.both (.slice 21 11 1826#11) (.slice 13 3 3#3), 2111⟩,
    ⟨.both (.slice 21 11 1830#11) (.slice 13 3 3#3), 2112⟩,
    ⟨.both (.slice 21 11 1834#11) (.slice 13 3 3#3), 2113⟩,
    ⟨.both (.slice 21 11 1838#11) (.slice 13 3 3#3), 2114⟩,
    ⟨.both (.slice 21 11 1827#11) (.slice 13 3 3#3), 2115⟩,
    ⟨.both (.slice 21 11 1831#11) (.slice 13 3 3#3), 2116⟩,
    ⟨.both (.slice 21 11 1835#11) (.slice 13 3 3#3), 2117⟩,
    ⟨.both (.slice 21 11 1839#11) (.slice 13 3 3#3), 2118⟩,
    ⟨.both (.slice 21 11 1827#11) (.slice 13 3 0#3), 2119⟩,
    ⟨.both (.slice 21 11 1829#11) (.slice 13 3 0#3), 2120⟩,
    ⟨.both (.slice 21 11 1831#11) (.slice 13 3 0#3), 2121⟩,
    ⟨.both (.slice 21 11 1824#11) (.both (.slice 15 1 1#1) (.slice 13 1 0#1)), 2122⟩,
    ⟨.both (.slice 21 11 1828#11) (.both (.slice 15 1 1#1) (.slice 13 1 0#1)), 2123⟩,
    ⟨.both (.slice 21 11 1832#11) (.both (.slice 15 1 1#1) (.slice 13 1 0#1)), 2124⟩,
    ⟨.both (.slice 21 11 1836#11) (.both (.slice 15 1 1#1) (.slice 13 1 0#1)), 2125⟩,
    ⟨.both (.slice 21 11 1826#11) (.both (.slice 15 1 1#1) (.slice 13 1 0#1)), 2126⟩,
    ⟨.both (.slice 21 11 1830#11) (.both (.slice 15 1 1#1) (.slice 13 1 0#1)), 2127⟩,
    ⟨.both (.slice 21 11 1834#11) (.both (.slice 15 1 1#1) (.slice 13 1 0#1)), 2128⟩,
    ⟨.both (.slice 21 11 1829#11) (.both (.slice 15 1 1#1) (.slice 13 1 0#1)), 2129⟩,
    ⟨.both (.slice 21 11 1833#11) (.both (.slice 15 1 1#1) (.slice 13 1 0#1)), 2130⟩,
    ⟨.both (.slice 21 11 1837#11) (.both (.slice 15 1 1#1) (.slice 13 1 0#1)), 2131⟩,
    ⟨.both (.slice 21 11 1831#11) (.both (.slice 15 1 1#1) (.slice 13 1 0#1)), 2132⟩
  ]

noncomputable def actions (pc : Int) (w : BitVec 32) : List (SailM Unit) :=
  [
    (decode_LD1SW_Z_P_BZ_D_64_scaled (fld w 16 5) (fld w 14 1) (fld w 13 1) (fld w 10 3) (fld w 5
        5) (fld w 0 5)),
    (decode_LDFF1W_Z_P_BZ_D_64_scaled (fld w 16 5) (fld w 14 1) (fld w 13 1) (fld w 10 3) (fld w 5
        5) (fld w 0 5)),
    (decode_LDFF1SW_Z_P_BZ_D_64_scaled (fld w 16 5) (fld w 14 1) (fld w 13 1) (fld w 10 3) (fld w 5
        5) (fld w 0 5)),
    (decode_LD1D_Z_P_BZ_D_64_scaled (fld w 16 5) (fld w 14 1) (fld w 13 1) (fld w 10 3) (fld w 5
        5) (fld w 0 5)),
    (decode_LDFF1D_Z_P_BZ_D_64_scaled (fld w 16 5) (fld w 14 1) (fld w 13 1) (fld w 10 3) (fld w 5
        5) (fld w 0 5)),
    (decode_ST1B_Z_P_BR__ (fld w 21 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_ST1H_Z_P_BR__ (fld w 21 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_ST1W_Z_P_BR__ (fld w 21 1) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_ST1D_Z_P_BR__ (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_ST1W_Z_P_BR_U128 (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_ST1D_Z_P_BR_U128 (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_STR_P_BI__ (fld w 16 6) (fld w 10 3) (fld w 5 5) (fld w 0 4)),
    (decode_STR_Z_BI__ (fld w 16 6) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_STNT1B_Z_P_BR_Contiguous (fld w 23 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0
        5)),
    (decode_STNT1H_Z_P_BR_Contiguous (fld w 23 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0
        5)),
    (decode_STNT1W_Z_P_BR_Contiguous (fld w 23 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0
        5)),
    (decode_STNT1D_Z_P_BR_Contiguous (fld w 23 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0
        5)),
    (decode_ST2B_Z_P_BR_Contiguous (fld w 23 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_ST2H_Z_P_BR_Contiguous (fld w 23 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_ST2W_Z_P_BR_Contiguous (fld w 23 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_ST2D_Z_P_BR_Contiguous (fld w 23 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_ST3B_Z_P_BR_Contiguous (fld w 23 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_ST3H_Z_P_BR_Contiguous (fld w 23 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_ST3W_Z_P_BR_Contiguous (fld w 23 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_ST3D_Z_P_BR_Contiguous (fld w 23 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_ST4B_Z_P_BR_Contiguous (fld w 23 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_ST4H_Z_P_BR_Contiguous (fld w 23 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_ST4W_Z_P_BR_Contiguous (fld w 23 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_ST4D_Z_P_BR_Contiguous (fld w 23 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_ST2Q_Z_P_BR_Contiguous (fld w 22 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_ST3Q_Z_P_BR_Contiguous (fld w 22 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_ST4Q_Z_P_BR_Contiguous (fld w 22 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_ST1B_Z_P_BZ_D_x32_unscaled (fld w 23 2) (fld w 16 5) (fld w 14 1) (fld w 10 3) (fld w 5
        5) (fld w 0 5)),
    (decode_ST1H_Z_P_BZ_D_x32_unscaled (fld w 23 2) (fld w 16 5) (fld w 14 1) (fld w 10 3) (fld w 5
        5) (fld w 0 5)),
    (decode_ST1W_Z_P_BZ_D_x32_unscaled (fld w 23 2) (fld w 16 5) (fld w 14 1) (fld w 10 3) (fld w 5
        5) (fld w 0 5)),
    (decode_ST1D_Z_P_BZ_D_x32_unscaled (fld w 23 2) (fld w 16 5) (fld w 14 1) (fld w 10 3) (fld w 5
        5) (fld w 0 5)),
    (decode_ST1B_Z_P_BZ_S_x32_unscaled (fld w 23 2) (fld w 16 5) (fld w 14 1) (fld w 10 3) (fld w 5
        5) (fld w 0 5)),
    (decode_ST1H_Z_P_BZ_S_x32_unscaled (fld w 23 2) (fld w 16 5) (fld w 14 1) (fld w 10 3) (fld w 5
        5) (fld w 0 5)),
    (decode_ST1W_Z_P_BZ_S_x32_unscaled (fld w 23 2) (fld w 16 5) (fld w 14 1) (fld w 10 3) (fld w 5
        5) (fld w 0 5)),
    (decode_ST1H_Z_P_BZ_D_x32_scaled (fld w 23 2) (fld w 16 5) (fld w 14 1) (fld w 10 3) (fld w 5
        5) (fld w 0 5)),
    (decode_ST1W_Z_P_BZ_D_x32_scaled (fld w 23 2) (fld w 16 5) (fld w 14 1) (fld w 10 3) (fld w 5
        5) (fld w 0 5)),
    (decode_ST1D_Z_P_BZ_D_x32_scaled (fld w 23 2) (fld w 16 5) (fld w 14 1) (fld w 10 3) (fld w 5
        5) (fld w 0 5)),
    (decode_ST1H_Z_P_BZ_S_x32_scaled (fld w 23 2) (fld w 16 5) (fld w 14 1) (fld w 10 3) (fld w 5
        5) (fld w 0 5))
  ]

noncomputable def entries (pc : Int) (word : BitVec 32) : List Arm :=
  routes.zipWith (fun r a => ⟨r, a⟩) (actions pc word)

theorem entries_routes (pc : Int) (word : BitVec 32) :
    (entries pc word).map Arm.route = routes := by
  rfl

theorem exactSegment (pc : Int) (word : BitVec 32) :
    __DecodeA64_SVE__seg26 pc word = runSegment word (entries pc word) := by
  unfold __DecodeA64_SVE__seg26 entries routes actions
  simp (config := {decide := true}) only [List.zipWith, runSegment, fld, Guard.test,
    Sail.BitVec.extractLsb, BitVec.extractLsb, Sail.BitVec.castWidth_eq, Nat.reduceSub,
        Nat.reduceAdd,
    singletonSlice, BitVec.extractLsb'_eq_self, Bool.and_assoc, Bool.or_assoc] <;> rfl

end IsaWitness.ModelIface.Decode.Groups.SVE.S26
