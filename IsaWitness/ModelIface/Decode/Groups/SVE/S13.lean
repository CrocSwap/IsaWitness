/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.SimdRouting

@[expose] public section

/-! Scratch probe: SVE segment 13 as a route table (D776). -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode.SimdRouting
set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.Groups.SVE.S13

def routes : List Route :=
  [
    ⟨.both (.slice 24 8 69#8) (.both (.slice 21 1 0#1) (.slice 10 6 24#6)), 1588⟩,
    ⟨.both (.slice 24 8 68#8) (.both (.slice 21 1 0#1) (.slice 10 6 17#6)), 1589⟩,
    ⟨.both (.slice 24 8 68#8) (.both (.slice 21 1 0#1) (.slice 10 6 16#6)), 1590⟩,
    ⟨.both (.slice 24 8 68#8) (.both (.slice 21 1 0#1) (.slice 10 6 19#6)), 1591⟩,
    ⟨.both (.slice 24 8 68#8) (.both (.slice 21 1 0#1) (.slice 10 6 18#6)), 1592⟩,
    ⟨.both (.slice 24 8 68#8) (.both (.slice 21 1 0#1) (.slice 10 6 25#6)), 1593⟩,
    ⟨.both (.slice 24 8 68#8) (.both (.slice 21 1 0#1) (.slice 10 6 24#6)), 1594⟩,
    ⟨.both (.slice 24 8 68#8) (.both (.slice 21 1 0#1) (.slice 10 6 21#6)), 1595⟩,
    ⟨.both (.slice 24 8 68#8) (.both (.slice 21 1 0#1) (.slice 10 6 20#6)), 1596⟩,
    ⟨.both (.slice 24 8 68#8) (.both (.slice 21 1 0#1) (.slice 10 6 23#6)), 1597⟩,
    ⟨.both (.slice 24 8 68#8) (.both (.slice 21 1 0#1) (.slice 10 6 22#6)), 1598⟩,
    ⟨.both (.slice 24 8 68#8) (.both (.slice 21 1 0#1) (.slice 10 6 27#6)), 1599⟩,
    ⟨.both (.slice 24 8 68#8) (.both (.slice 21 1 0#1) (.slice 10 6 26#6)), 1600⟩,
    ⟨.both (.slice 24 8 69#8) (.both (.slice 21 1 0#1) (.slice 10 6 49#6)), 1601⟩,
    ⟨.both (.slice 24 8 69#8) (.both (.slice 21 1 0#1) (.slice 10 6 48#6)), 1602⟩,
    ⟨.both (.slice 24 8 69#8) (.both (.slice 21 1 0#1) (.slice 10 6 51#6)), 1603⟩,
    ⟨.both (.slice 24 8 69#8) (.both (.slice 21 1 0#1) (.slice 10 6 50#6)), 1604⟩,
    ⟨.both (.slice 24 8 69#8) (.both (.slice 21 1 0#1) (.slice 10 6 62#6)), 1605⟩,
    ⟨.both (.slice 24 8 69#8) (.both (.slice 21 1 0#1) (.slice 10 6 63#6)), 1606⟩,
    ⟨.both (.slice 24 8 69#8) (.both (.slice 21 1 0#1) (.slice 10 6 17#6)), 1607⟩,
    ⟨.both (.slice 24 8 69#8) (.both (.slice 21 1 0#1) (.slice 10 6 16#6)), 1608⟩,
    ⟨.both (.slice 24 8 69#8) (.both (.slice 21 1 0#1) (.slice 10 6 19#6)), 1609⟩,
    ⟨.both (.slice 24 8 69#8) (.both (.slice 21 1 0#1) (.slice 10 6 18#6)), 1610⟩,
    ⟨.both (.slice 24 8 69#8) (.both (.slice 21 1 0#1) (.slice 10 6 21#6)), 1611⟩,
    ⟨.both (.slice 24 8 69#8) (.both (.slice 21 1 0#1) (.slice 10 6 20#6)), 1612⟩,
    ⟨.both (.slice 24 8 69#8) (.both (.slice 21 1 0#1) (.slice 10 6 23#6)), 1613⟩,
    ⟨.both (.slice 24 8 69#8) (.both (.slice 21 1 0#1) (.slice 10 6 22#6)), 1614⟩,
    ⟨.both (.slice 21 11 33#11) (.slice 10 6 25#6), 1615⟩,
    ⟨.both (.slice 24 8 69#8) (.both (.slice 21 1 0#1) (.slice 10 6 27#6)), 1616⟩,
    ⟨.both (.slice 24 8 69#8) (.both (.slice 21 1 0#1) (.slice 10 6 26#6)), 1617⟩,
    ⟨.both (.slice 21 11 552#11) (.slice 10 6 27#6), 1618⟩,
    ⟨.both (.slice 21 11 552#11) (.slice 10 6 26#6), 1619⟩,
    ⟨.both (.slice 24 8 68#8) (.slice 13 9 68#9), 1620⟩,
    ⟨.both (.slice 24 8 68#8) (.slice 13 9 76#9), 1621⟩,
    ⟨.both (.slice 24 8 68#8) (.slice 13 9 20#9), 1622⟩,
    ⟨.both (.slice 24 8 68#8) (.slice 13 9 28#9), 1623⟩
  ]

noncomputable def actions (pc : Int) (w : BitVec 32) : List (SailM Unit) :=
  [
    (decode_SQDMULLB_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 11 1) (fld w 10 1) (fld w 5 5) (fld w 0
        5)),
    (decode_SMLALT_Z_ZZZ__ (fld w 22 2) (fld w 16 5) (fld w 12 1) (fld w 11 1) (fld w 10 1) (fld w 5
        5) (fld w 0 5)),
    (decode_SMLALB_Z_ZZZ__ (fld w 22 2) (fld w 16 5) (fld w 12 1) (fld w 11 1) (fld w 10 1) (fld w 5
        5) (fld w 0 5)),
    (decode_UMLALT_Z_ZZZ__ (fld w 22 2) (fld w 16 5) (fld w 12 1) (fld w 11 1) (fld w 10 1) (fld w 5
        5) (fld w 0 5)),
    (decode_UMLALB_Z_ZZZ__ (fld w 22 2) (fld w 16 5) (fld w 12 1) (fld w 11 1) (fld w 10 1) (fld w 5
        5) (fld w 0 5)),
    (decode_SQDMLALT_Z_ZZZ__ (fld w 22 2) (fld w 16 5) (fld w 11 1) (fld w 10 1) (fld w 5 5) (fld w
        0 5)),
    (decode_SQDMLALB_Z_ZZZ__ (fld w 22 2) (fld w 16 5) (fld w 11 1) (fld w 10 1) (fld w 5 5) (fld w
        0 5)),
    (decode_SMLSLT_Z_ZZZ__ (fld w 22 2) (fld w 16 5) (fld w 12 1) (fld w 11 1) (fld w 10 1) (fld w 5
        5) (fld w 0 5)),
    (decode_SMLSLB_Z_ZZZ__ (fld w 22 2) (fld w 16 5) (fld w 12 1) (fld w 11 1) (fld w 10 1) (fld w 5
        5) (fld w 0 5)),
    (decode_UMLSLT_Z_ZZZ__ (fld w 22 2) (fld w 16 5) (fld w 12 1) (fld w 11 1) (fld w 10 1) (fld w 5
        5) (fld w 0 5)),
    (decode_UMLSLB_Z_ZZZ__ (fld w 22 2) (fld w 16 5) (fld w 12 1) (fld w 11 1) (fld w 10 1) (fld w 5
        5) (fld w 0 5)),
    (decode_SQDMLSLT_Z_ZZZ__ (fld w 22 2) (fld w 16 5) (fld w 11 1) (fld w 10 1) (fld w 5 5) (fld w
        0 5)),
    (decode_SQDMLSLB_Z_ZZZ__ (fld w 22 2) (fld w 16 5) (fld w 11 1) (fld w 10 1) (fld w 5 5) (fld w
        0 5)),
    (decode_SABALT_Z_ZZZ__ (fld w 22 2) (fld w 16 5) (fld w 11 1) (fld w 10 1) (fld w 5 5) (fld w 0
        5)),
    (decode_SABALB_Z_ZZZ__ (fld w 22 2) (fld w 16 5) (fld w 11 1) (fld w 10 1) (fld w 5 5) (fld w 0
        5)),
    (decode_UABALT_Z_ZZZ__ (fld w 22 2) (fld w 16 5) (fld w 11 1) (fld w 10 1) (fld w 5 5) (fld w 0
        5)),
    (decode_UABALB_Z_ZZZ__ (fld w 22 2) (fld w 16 5) (fld w 11 1) (fld w 10 1) (fld w 5 5) (fld w 0
        5)),
    (decode_SABA_Z_ZZZ__ (fld w 22 2) (fld w 16 5) (fld w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_UABA_Z_ZZZ__ (fld w 22 2) (fld w 16 5) (fld w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_SADDWT_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 12 1) (fld w 11 1) (fld w 10 1) (fld w 5
        5) (fld w 0 5)),
    (decode_SADDWB_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 12 1) (fld w 11 1) (fld w 10 1) (fld w 5
        5) (fld w 0 5)),
    (decode_UADDWT_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 12 1) (fld w 11 1) (fld w 10 1) (fld w 5
        5) (fld w 0 5)),
    (decode_UADDWB_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 12 1) (fld w 11 1) (fld w 10 1) (fld w 5
        5) (fld w 0 5)),
    (decode_SSUBWT_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 12 1) (fld w 11 1) (fld w 10 1) (fld w 5
        5) (fld w 0 5)),
    (decode_SSUBWB_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 12 1) (fld w 11 1) (fld w 10 1) (fld w 5
        5) (fld w 0 5)),
    (decode_USUBWT_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 12 1) (fld w 11 1) (fld w 10 1) (fld w 5
        5) (fld w 0 5)),
    (decode_USUBWB_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 12 1) (fld w 11 1) (fld w 10 1) (fld w 5
        5) (fld w 0 5)),
    (decode_PMUL_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 5 5) (fld w 0 5)),
    (decode_PMULLT_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 11 1) (fld w 10 1) (fld w 5 5) (fld w 0
        5)),
    (decode_PMULLB_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 11 1) (fld w 10 1) (fld w 5 5) (fld w 0
        5)),
    (decode_PMULLT_Z_ZZ_Q (fld w 22 2) (fld w 16 5) (fld w 11 1) (fld w 10 1) (fld w 5 5) (fld w 0
        5)),
    (decode_PMULLB_Z_ZZ_Q (fld w 22 2) (fld w 16 5) (fld w 11 1) (fld w 10 1) (fld w 5 5) (fld w 0
        5)),
    (decode_SQSHL_Z_P_ZZ__ (fld w 22 2) (fld w 19 1) (fld w 18 1) (fld w 17 1) (fld w 16 1) (fld w
        10 3) (fld w 5 5) (fld w 0 5)),
    (decode_UQSHL_Z_P_ZZ__ (fld w 22 2) (fld w 19 1) (fld w 18 1) (fld w 17 1) (fld w 16 1) (fld w
        10 3) (fld w 5 5) (fld w 0 5)),
    (decode_SRSHL_Z_P_ZZ__ (fld w 22 2) (fld w 19 1) (fld w 18 1) (fld w 17 1) (fld w 16 1) (fld w
        10 3) (fld w 5 5) (fld w 0 5)),
    (decode_URSHL_Z_P_ZZ__ (fld w 22 2) (fld w 19 1) (fld w 18 1) (fld w 17 1) (fld w 16 1) (fld w
        10 3) (fld w 5 5) (fld w 0 5))
  ]

noncomputable def entries (pc : Int) (word : BitVec 32) : List Arm :=
  routes.zipWith (fun r a => ⟨r, a⟩) (actions pc word)

theorem entries_routes (pc : Int) (word : BitVec 32) :
    (entries pc word).map Arm.route = routes := by
  rfl

theorem exactSegment (pc : Int) (word : BitVec 32) :
    __DecodeA64_SVE__seg13 pc word = runSegment word (entries pc word) := by
  unfold __DecodeA64_SVE__seg13 entries routes actions
  simp (config := {decide := true}) only [List.zipWith, runSegment, fld, Guard.test,
    Sail.BitVec.extractLsb, BitVec.extractLsb, Sail.BitVec.castWidth_eq, Nat.reduceSub,
        Nat.reduceAdd,
    singletonSlice, BitVec.extractLsb'_eq_self, Bool.and_assoc, Bool.or_assoc] <;> rfl

end IsaWitness.ModelIface.Decode.Groups.SVE.S13
