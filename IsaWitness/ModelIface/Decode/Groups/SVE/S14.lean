/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.SimdRouting

@[expose] public section

/-! Scratch probe: SVE segment 14 as a route table (D776). -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode.SimdRouting
set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.Groups.SVE.S14

def routes : List Route :=
  [
    ⟨.both (.slice 24 8 68#8) (.slice 13 9 84#9), 1624⟩,
    ⟨.both (.slice 24 8 68#8) (.slice 13 9 92#9), 1625⟩,
    ⟨.both (.slice 24 8 68#8) (.slice 13 9 100#9), 1626⟩,
    ⟨.both (.slice 24 8 68#8) (.slice 13 9 108#9), 1627⟩,
    ⟨.both (.slice 24 8 68#8) (.slice 13 9 52#9), 1628⟩,
    ⟨.both (.slice 24 8 68#8) (.slice 13 9 60#9), 1629⟩,
    ⟨.both (.slice 24 8 68#8) (.slice 13 9 116#9), 1630⟩,
    ⟨.both (.slice 24 8 68#8) (.slice 13 9 124#9), 1631⟩,
    ⟨.both (.slice 24 8 69#8) (.both (.slice 21 1 1#1) (.slice 10 6 24#6)), 1632⟩,
    ⟨.both (.slice 24 8 69#8) (.both (.slice 21 1 1#1) (.slice 10 6 25#6)), 1633⟩,
    ⟨.both (.slice 24 8 69#8) (.both (.slice 21 1 1#1) (.slice 10 6 28#6)), 1634⟩,
    ⟨.both (.slice 24 8 69#8) (.both (.slice 21 1 1#1) (.slice 10 6 29#6)), 1635⟩,
    ⟨.both (.slice 24 8 69#8) (.both (.slice 21 1 1#1) (.slice 10 6 26#6)), 1636⟩,
    ⟨.both (.slice 24 8 69#8) (.both (.slice 21 1 1#1) (.slice 10 6 27#6)), 1637⟩,
    ⟨.both (.slice 24 8 69#8) (.both (.slice 21 1 1#1) (.slice 10 6 30#6)), 1638⟩,
    ⟨.both (.slice 24 8 69#8) (.both (.slice 21 1 1#1) (.slice 10 6 31#6)), 1639⟩,
    ⟨.both (.slice 24 8 69#8) (.both (.slice 21 1 0#1) (.slice 10 6 12#6)), 1640⟩,
    ⟨.both (.slice 24 8 69#8) (.both (.slice 21 1 0#1) (.slice 10 6 13#6)), 1641⟩,
    ⟨.both (.slice 24 8 69#8) (.both (.slice 21 1 0#1) (.slice 10 6 14#6)), 1642⟩,
    ⟨.both (.slice 24 8 69#8) (.both (.slice 21 1 0#1) (.slice 10 6 15#6)), 1643⟩,
    ⟨.both (.slice 24 8 69#8) (.both (.slice 21 1 0#1) (.slice 10 6 0#6)), 1644⟩,
    ⟨.both (.slice 24 8 69#8) (.both (.slice 21 1 0#1) (.slice 10 6 1#6)), 1645⟩,
    ⟨.both (.slice 24 8 69#8) (.both (.slice 21 1 0#1) (.slice 10 6 4#6)), 1646⟩,
    ⟨.both (.slice 24 8 69#8) (.both (.slice 21 1 0#1) (.slice 10 6 5#6)), 1647⟩,
    ⟨.both (.slice 24 8 69#8) (.both (.slice 21 1 0#1) (.slice 10 6 2#6)), 1648⟩,
    ⟨.both (.slice 24 8 69#8) (.both (.slice 21 1 0#1) (.slice 10 6 3#6)), 1649⟩,
    ⟨.both (.slice 24 8 69#8) (.both (.slice 21 1 0#1) (.slice 10 6 6#6)), 1650⟩,
    ⟨.both (.slice 24 8 69#8) (.both (.slice 21 1 0#1) (.slice 10 6 7#6)), 1651⟩,
    ⟨.both (.slice 24 8 69#8) (.both (.slice 21 1 0#1) (.slice 10 6 32#6)), 1652⟩,
    ⟨.both (.slice 24 8 69#8) (.both (.slice 21 1 0#1) (.slice 10 6 34#6)), 1653⟩,
    ⟨.both (.slice 24 8 69#8) (.both (.slice 21 1 0#1) (.slice 10 6 35#6)), 1654⟩,
    ⟨.both (.slice 24 8 69#8) (.slice 11 11 27#11), 1655⟩,
    ⟨.both (.slice 24 8 69#8) (.slice 11 11 59#11), 1656⟩,
    ⟨.both (.slice 24 8 68#8) (.both (.slice 21 1 0#1) (.slice 12 4 2#4)), 1657⟩,
    ⟨.both (.slice 21 11 549#11) (.slice 12 4 6#4), 1658⟩
  ]

noncomputable def actions (pc : Int) (w : BitVec 32) : List (SailM Unit) :=
  [
    (decode_SQRSHL_Z_P_ZZ__ (fld w 22 2) (fld w 19 1) (fld w 18 1) (fld w 17 1) (fld w 16 1) (fld w
        10 3) (fld w 5 5) (fld w 0 5)),
    (decode_UQRSHL_Z_P_ZZ__ (fld w 22 2) (fld w 19 1) (fld w 18 1) (fld w 17 1) (fld w 16 1) (fld w
        10 3) (fld w 5 5) (fld w 0 5)),
    (decode_SQSHLR_Z_P_ZZ__ (fld w 22 2) (fld w 19 1) (fld w 18 1) (fld w 17 1) (fld w 16 1) (fld w
        10 3) (fld w 5 5) (fld w 0 5)),
    (decode_UQSHLR_Z_P_ZZ__ (fld w 22 2) (fld w 19 1) (fld w 18 1) (fld w 17 1) (fld w 16 1) (fld w
        10 3) (fld w 5 5) (fld w 0 5)),
    (decode_SRSHLR_Z_P_ZZ__ (fld w 22 2) (fld w 19 1) (fld w 18 1) (fld w 17 1) (fld w 16 1) (fld w
        10 3) (fld w 5 5) (fld w 0 5)),
    (decode_URSHLR_Z_P_ZZ__ (fld w 22 2) (fld w 19 1) (fld w 18 1) (fld w 17 1) (fld w 16 1) (fld w
        10 3) (fld w 5 5) (fld w 0 5)),
    (decode_SQRSHLR_Z_P_ZZ__ (fld w 22 2) (fld w 19 1) (fld w 18 1) (fld w 17 1) (fld w 16 1) (fld w
        10 3) (fld w 5 5) (fld w 0 5)),
    (decode_UQRSHLR_Z_P_ZZ__ (fld w 22 2) (fld w 19 1) (fld w 18 1) (fld w 17 1) (fld w 16 1) (fld w
        10 3) (fld w 5 5) (fld w 0 5)),
    (decode_ADDHNB_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 12 1) (fld w 11 1) (fld w 10 1) (fld w 5
        5) (fld w 0 5)),
    (decode_ADDHNT_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 12 1) (fld w 11 1) (fld w 10 1) (fld w 5
        5) (fld w 0 5)),
    (decode_SUBHNB_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 12 1) (fld w 11 1) (fld w 10 1) (fld w 5
        5) (fld w 0 5)),
    (decode_SUBHNT_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 12 1) (fld w 11 1) (fld w 10 1) (fld w 5
        5) (fld w 0 5)),
    (decode_RADDHNB_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 12 1) (fld w 11 1) (fld w 10 1) (fld w 5
        5) (fld w 0 5)),
    (decode_RADDHNT_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 12 1) (fld w 11 1) (fld w 10 1) (fld w 5
        5) (fld w 0 5)),
    (decode_RSUBHNB_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 12 1) (fld w 11 1) (fld w 10 1) (fld w 5
        5) (fld w 0 5)),
    (decode_RSUBHNT_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 12 1) (fld w 11 1) (fld w 10 1) (fld w 5
        5) (fld w 0 5)),
    (decode_SABDLB_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 12 1) (fld w 11 1) (fld w 10 1) (fld w 5
        5) (fld w 0 5)),
    (decode_SABDLT_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 12 1) (fld w 11 1) (fld w 10 1) (fld w 5
        5) (fld w 0 5)),
    (decode_UABDLB_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 12 1) (fld w 11 1) (fld w 10 1) (fld w 5
        5) (fld w 0 5)),
    (decode_UABDLT_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 12 1) (fld w 11 1) (fld w 10 1) (fld w 5
        5) (fld w 0 5)),
    (decode_SADDLB_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 12 1) (fld w 11 1) (fld w 10 1) (fld w 5
        5) (fld w 0 5)),
    (decode_SADDLT_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 12 1) (fld w 11 1) (fld w 10 1) (fld w 5
        5) (fld w 0 5)),
    (decode_SSUBLB_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 12 1) (fld w 11 1) (fld w 10 1) (fld w 5
        5) (fld w 0 5)),
    (decode_SSUBLT_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 12 1) (fld w 11 1) (fld w 10 1) (fld w 5
        5) (fld w 0 5)),
    (decode_UADDLB_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 12 1) (fld w 11 1) (fld w 10 1) (fld w 5
        5) (fld w 0 5)),
    (decode_UADDLT_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 12 1) (fld w 11 1) (fld w 10 1) (fld w 5
        5) (fld w 0 5)),
    (decode_USUBLB_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 12 1) (fld w 11 1) (fld w 10 1) (fld w 5
        5) (fld w 0 5)),
    (decode_USUBLT_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 12 1) (fld w 11 1) (fld w 10 1) (fld w 5
        5) (fld w 0 5)),
    (decode_SADDLBT_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 11 1) (fld w 10 1) (fld w 5 5) (fld w 0
        5)),
    (decode_SSUBLBT_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 11 1) (fld w 10 1) (fld w 5 5) (fld w 0
        5)),
    (decode_SSUBLTB_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 11 1) (fld w 10 1) (fld w 5 5) (fld w 0
        5)),
    (decode_CADD_Z_ZZ__ (fld w 22 2) (fld w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_SQCADD_Z_ZZ__ (fld w 22 2) (fld w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_CMLA_Z_ZZZ__ (fld w 22 2) (fld w 16 5) (fld w 10 2) (fld w 5 5) (fld w 0 5)),
    (decode_CMLA_Z_ZZZi_H (fld w 22 2) (fld w 19 2) (fld w 16 3) (fld w 10 2) (fld w 5 5) (fld w 0
        5))
  ]

noncomputable def entries (pc : Int) (word : BitVec 32) : List Arm :=
  routes.zipWith (fun r a => ⟨r, a⟩) (actions pc word)

theorem entries_routes (pc : Int) (word : BitVec 32) :
    (entries pc word).map Arm.route = routes := by
  rfl

theorem exactSegment (pc : Int) (word : BitVec 32) :
    __DecodeA64_SVE__seg14 pc word = runSegment word (entries pc word) := by
  unfold __DecodeA64_SVE__seg14 entries routes actions
  simp (config := {decide := true}) only [List.zipWith, runSegment, fld, Guard.test,
    Sail.BitVec.extractLsb, BitVec.extractLsb, Sail.BitVec.castWidth_eq, Nat.reduceSub,
        Nat.reduceAdd,
    singletonSlice, BitVec.extractLsb'_eq_self, Bool.and_assoc, Bool.or_assoc] <;> rfl

end IsaWitness.ModelIface.Decode.Groups.SVE.S14
