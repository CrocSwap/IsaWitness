/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.SimdRouting

@[expose] public section

/-! Scratch probe: SVE segment 12 as a route table (D776). -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode.SimdRouting
set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.Groups.SVE.S12

def routes : List Route :=
  [
    ⟨.both (.slice 23 9 138#9) (.both (.slice 21 1 1#1) (.slice 10 6 6#6)), 1554⟩,
    ⟨.both (.slice 23 9 138#9) (.both (.slice 21 1 1#1) (.slice 10 6 7#6)), 1555⟩,
    ⟨.both (.slice 23 9 138#9) (.both (.slice 21 1 1#1) (.slice 10 6 8#6)), 1556⟩,
    ⟨.both (.slice 23 9 138#9) (.both (.slice 21 1 1#1) (.slice 10 6 9#6)), 1557⟩,
    ⟨.both (.slice 23 9 138#9) (.both (.slice 21 1 1#1) (.slice 10 6 12#6)), 1558⟩,
    ⟨.both (.slice 23 9 138#9) (.both (.slice 21 1 1#1) (.slice 10 6 13#6)), 1559⟩,
    ⟨.both (.slice 23 9 138#9) (.both (.slice 21 1 1#1) (.slice 10 6 10#6)), 1560⟩,
    ⟨.both (.slice 23 9 138#9) (.both (.slice 21 1 1#1) (.slice 10 6 11#6)), 1561⟩,
    ⟨.both (.slice 23 9 138#9) (.both (.slice 21 1 1#1) (.slice 10 6 14#6)), 1562⟩,
    ⟨.both (.slice 23 9 138#9) (.both (.slice 21 1 1#1) (.slice 10 6 15#6)), 1563⟩,
    ⟨.both (.slice 23 9 138#9) (.both (.slice 21 1 1#1) (.slice 10 6 0#6)), 1564⟩,
    ⟨.both (.slice 23 9 138#9) (.both (.slice 21 1 1#1) (.slice 10 6 1#6)), 1565⟩,
    ⟨.both (.slice 23 9 138#9) (.both (.slice 21 1 1#1) (.slice 10 6 2#6)), 1566⟩,
    ⟨.both (.slice 23 9 138#9) (.both (.slice 21 1 1#1) (.slice 10 6 3#6)), 1567⟩,
    ⟨.both (.slice 24 8 4#8) (.slice 13 9 100#9), 1568⟩,
    ⟨.both (.slice 24 8 4#8) (.slice 13 9 108#9), 1569⟩,
    ⟨.both (.slice 24 8 4#8) (.slice 13 9 52#9), 1570⟩,
    ⟨.both (.slice 24 8 4#8) (.slice 13 9 60#9), 1571⟩,
    ⟨.both (.slice 24 8 4#8) (.slice 13 9 124#9), 1572⟩,
    ⟨.both (.slice 23 9 138#9) (.both (.slice 21 1 0#1) (.slice 10 6 40#6)), 1573⟩,
    ⟨.both (.slice 23 9 138#9) (.both (.slice 21 1 0#1) (.slice 10 6 41#6)), 1574⟩,
    ⟨.both (.slice 23 9 138#9) (.both (.slice 21 1 0#1) (.slice 10 6 42#6)), 1575⟩,
    ⟨.both (.slice 23 9 138#9) (.both (.slice 21 1 0#1) (.slice 10 6 43#6)), 1576⟩,
    ⟨.both (.slice 23 9 138#9) (.both (.slice 21 1 1#1) (.slice 10 9 16#9)), 1577⟩,
    ⟨.both (.slice 23 9 138#9) (.both (.slice 21 1 1#1) (.slice 10 9 18#9)), 1578⟩,
    ⟨.both (.slice 23 9 138#9) (.both (.slice 21 1 1#1) (.slice 10 9 20#9)), 1579⟩,
    ⟨.both (.slice 23 9 138#9) (.both (.slice 21 1 1#1) (.slice 10 9 17#9)), 1580⟩,
    ⟨.both (.slice 23 9 138#9) (.both (.slice 21 1 1#1) (.slice 10 9 19#9)), 1581⟩,
    ⟨.both (.slice 23 9 138#9) (.both (.slice 21 1 1#1) (.slice 10 9 21#9)), 1582⟩,
    ⟨.both (.slice 24 8 69#8) (.both (.slice 21 1 0#1) (.slice 10 6 29#6)), 1583⟩,
    ⟨.both (.slice 24 8 69#8) (.both (.slice 21 1 0#1) (.slice 10 6 28#6)), 1584⟩,
    ⟨.both (.slice 24 8 69#8) (.both (.slice 21 1 0#1) (.slice 10 6 31#6)), 1585⟩,
    ⟨.both (.slice 24 8 69#8) (.both (.slice 21 1 0#1) (.slice 10 6 30#6)), 1586⟩,
    ⟨.both (.slice 24 8 69#8) (.both (.slice 21 1 0#1) (.slice 10 6 25#6)), 1587⟩
  ]

noncomputable def actions (pc : Int) (w : BitVec 32) : List (SailM Unit) :=
  [
    (decode_RSHRNB_Z_ZI__ (fld w 22 1) (fld w 19 2) (fld w 16 3) (fld w 12 1) (fld w 11 1) (fld w 10
        1) (fld w 5 5) (fld w 0 5)),
    (decode_RSHRNT_Z_ZI__ (fld w 22 1) (fld w 19 2) (fld w 16 3) (fld w 12 1) (fld w 11 1) (fld w 10
        1) (fld w 5 5) (fld w 0 5)),
    (decode_SQSHRNB_Z_ZI__ (fld w 22 1) (fld w 19 2) (fld w 16 3) (fld w 12 1) (fld w 11 1) (fld w
        10 1) (fld w 5 5) (fld w 0 5)),
    (decode_SQSHRNT_Z_ZI__ (fld w 22 1) (fld w 19 2) (fld w 16 3) (fld w 12 1) (fld w 11 1) (fld w
        10 1) (fld w 5 5) (fld w 0 5)),
    (decode_UQSHRNB_Z_ZI__ (fld w 22 1) (fld w 19 2) (fld w 16 3) (fld w 12 1) (fld w 11 1) (fld w
        10 1) (fld w 5 5) (fld w 0 5)),
    (decode_UQSHRNT_Z_ZI__ (fld w 22 1) (fld w 19 2) (fld w 16 3) (fld w 12 1) (fld w 11 1) (fld w
        10 1) (fld w 5 5) (fld w 0 5)),
    (decode_SQRSHRNB_Z_ZI__ (fld w 22 1) (fld w 19 2) (fld w 16 3) (fld w 12 1) (fld w 11 1) (fld w
        10 1) (fld w 5 5) (fld w 0 5)),
    (decode_SQRSHRNT_Z_ZI__ (fld w 22 1) (fld w 19 2) (fld w 16 3) (fld w 12 1) (fld w 11 1) (fld w
        10 1) (fld w 5 5) (fld w 0 5)),
    (decode_UQRSHRNB_Z_ZI__ (fld w 22 1) (fld w 19 2) (fld w 16 3) (fld w 12 1) (fld w 11 1) (fld w
        10 1) (fld w 5 5) (fld w 0 5)),
    (decode_UQRSHRNT_Z_ZI__ (fld w 22 1) (fld w 19 2) (fld w 16 3) (fld w 12 1) (fld w 11 1) (fld w
        10 1) (fld w 5 5) (fld w 0 5)),
    (decode_SQSHRUNB_Z_ZI__ (fld w 22 1) (fld w 19 2) (fld w 16 3) (fld w 12 1) (fld w 11 1) (fld w
        10 1) (fld w 5 5) (fld w 0 5)),
    (decode_SQSHRUNT_Z_ZI__ (fld w 22 1) (fld w 19 2) (fld w 16 3) (fld w 12 1) (fld w 11 1) (fld w
        10 1) (fld w 5 5) (fld w 0 5)),
    (decode_SQRSHRUNB_Z_ZI__ (fld w 22 1) (fld w 19 2) (fld w 16 3) (fld w 12 1) (fld w 11 1) (fld w
        10 1) (fld w 5 5) (fld w 0 5)),
    (decode_SQRSHRUNT_Z_ZI__ (fld w 22 1) (fld w 19 2) (fld w 16 3) (fld w 12 1) (fld w 11 1) (fld w
        10 1) (fld w 5 5) (fld w 0 5)),
    (decode_SRSHR_Z_P_ZI__ (fld w 22 2) (fld w 17 1) (fld w 16 1) (fld w 10 3) (fld w 8 2) (fld w 5
        3) (fld w 0 5)),
    (decode_URSHR_Z_P_ZI__ (fld w 22 2) (fld w 17 1) (fld w 16 1) (fld w 10 3) (fld w 8 2) (fld w 5
        3) (fld w 0 5)),
    (decode_SQSHL_Z_P_ZI__ (fld w 22 2) (fld w 17 1) (fld w 16 1) (fld w 10 3) (fld w 8 2) (fld w 5
        3) (fld w 0 5)),
    (decode_UQSHL_Z_P_ZI__ (fld w 22 2) (fld w 17 1) (fld w 16 1) (fld w 10 3) (fld w 8 2) (fld w 5
        3) (fld w 0 5)),
    (decode_SQSHLU_Z_P_ZI__ (fld w 22 2) (fld w 17 1) (fld w 16 1) (fld w 10 3) (fld w 8 2) (fld w 5
        3) (fld w 0 5)),
    (decode_SSHLLB_Z_ZI__ (fld w 22 1) (fld w 19 2) (fld w 16 3) (fld w 11 1) (fld w 10 1) (fld w 5
        5) (fld w 0 5)),
    (decode_SSHLLT_Z_ZI__ (fld w 22 1) (fld w 19 2) (fld w 16 3) (fld w 11 1) (fld w 10 1) (fld w 5
        5) (fld w 0 5)),
    (decode_USHLLB_Z_ZI__ (fld w 22 1) (fld w 19 2) (fld w 16 3) (fld w 11 1) (fld w 10 1) (fld w 5
        5) (fld w 0 5)),
    (decode_USHLLT_Z_ZI__ (fld w 22 1) (fld w 19 2) (fld w 16 3) (fld w 11 1) (fld w 10 1) (fld w 5
        5) (fld w 0 5)),
    (decode_SQXTNB_Z_ZZ__ (fld w 22 1) (fld w 19 2) (fld w 11 1) (fld w 10 1) (fld w 5 5) (fld w 0
        5)),
    (decode_UQXTNB_Z_ZZ__ (fld w 22 1) (fld w 19 2) (fld w 11 1) (fld w 10 1) (fld w 5 5) (fld w 0
        5)),
    (decode_SQXTUNB_Z_ZZ__ (fld w 22 1) (fld w 19 2) (fld w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_SQXTNT_Z_ZZ__ (fld w 22 1) (fld w 19 2) (fld w 11 1) (fld w 10 1) (fld w 5 5) (fld w 0
        5)),
    (decode_UQXTNT_Z_ZZ__ (fld w 22 1) (fld w 19 2) (fld w 11 1) (fld w 10 1) (fld w 5 5) (fld w 0
        5)),
    (decode_SQXTUNT_Z_ZZ__ (fld w 22 1) (fld w 19 2) (fld w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_SMULLT_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 11 1) (fld w 10 1) (fld w 5 5) (fld w 0
        5)),
    (decode_SMULLB_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 11 1) (fld w 10 1) (fld w 5 5) (fld w 0
        5)),
    (decode_UMULLT_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 11 1) (fld w 10 1) (fld w 5 5) (fld w 0
        5)),
    (decode_UMULLB_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 11 1) (fld w 10 1) (fld w 5 5) (fld w 0
        5)),
    (decode_SQDMULLT_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 11 1) (fld w 10 1) (fld w 5 5) (fld w 0
        5))
  ]

noncomputable def entries (pc : Int) (word : BitVec 32) : List Arm :=
  routes.zipWith (fun r a => ⟨r, a⟩) (actions pc word)

theorem entries_routes (pc : Int) (word : BitVec 32) :
    (entries pc word).map Arm.route = routes := by
  rfl

theorem exactSegment (pc : Int) (word : BitVec 32) :
    __DecodeA64_SVE__seg12 pc word = runSegment word (entries pc word) := by
  unfold __DecodeA64_SVE__seg12 entries routes actions
  simp (config := {decide := true}) only [List.zipWith, runSegment, fld, Guard.test,
    Sail.BitVec.extractLsb, BitVec.extractLsb, Sail.BitVec.castWidth_eq, Nat.reduceSub,
        Nat.reduceAdd,
    singletonSlice, BitVec.extractLsb'_eq_self, Bool.and_assoc, Bool.or_assoc] <;> rfl

end IsaWitness.ModelIface.Decode.Groups.SVE.S12
