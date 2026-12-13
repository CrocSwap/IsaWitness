/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.SimdRouting

@[expose] public section

/-! Scratch probe: SVE segment 9 as a route table (D776). -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode.SimdRouting
set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.Groups.SVE.S09

def routes : List Route :=
  [
    ⟨.both (.slice 21 11 45#11) (.slice 10 6 0#6), 1423⟩,
    ⟨.both (.slice 21 11 45#11) (.slice 10 6 1#6), 1424⟩,
    ⟨.both (.slice 21 11 45#11) (.slice 10 6 2#6), 1425⟩,
    ⟨.both (.slice 21 11 45#11) (.slice 10 6 3#6), 1426⟩,
    ⟨.both (.slice 24 8 5#8) (.slice 13 9 389#9), 1427⟩,
    ⟨.both (.slice 24 8 5#8) (.slice 13 9 397#9), 1428⟩,
    ⟨.both (.slice 24 8 5#8) (.slice 13 9 340#9), 1429⟩,
    ⟨.both (.slice 24 8 5#8) (.slice 13 9 348#9), 1430⟩,
    ⟨.both (.slice 24 8 5#8) (.slice 13 9 324#9), 1431⟩,
    ⟨.both (.slice 24 8 5#8) (.slice 13 9 332#9), 1432⟩,
    ⟨.both (.slice 24 8 5#8) (.slice 13 9 268#9), 1433⟩,
    ⟨.both (.slice 24 8 5#8) (.slice 13 9 356#9), 1434⟩,
    ⟨.both (.slice 24 8 5#8) (.slice 13 9 364#9), 1435⟩,
    ⟨.both (.slice 21 11 41#11) (.slice 13 3 0#3), 1436⟩,
    ⟨.both (.slice 21 11 43#11) (.slice 13 3 0#3), 1437⟩,
    ⟨.both (.slice 24 8 5#8) (.slice 13 9 325#9), 1438⟩,
    ⟨.both (.slice 24 8 5#8) (.slice 13 9 260#9), 1439⟩,
    ⟨.both (.slice 24 8 5#8) (.both (.slice 21 1 1#1) (.slice 10 6 8#6)), 1440⟩,
    ⟨.both (.slice 24 8 5#8) (.slice 10 12 2062#12), 1441⟩,
    ⟨.both (.slice 24 8 5#8) (.slice 13 9 261#9), 1442⟩,
    ⟨.both (.slice 24 8 5#8) (.slice 13 9 269#9), 1443⟩,
    ⟨.both (.slice 24 8 5#8) (.slice 13 9 276#9), 1444⟩,
    ⟨.both (.slice 24 8 5#8) (.slice 13 9 284#9), 1445⟩,
    ⟨.both (.slice 9 23 170016#23) (.slice 4 1 0#1), 1446⟩,
    ⟨.both (.slice 9 23 170144#23) (.slice 4 1 0#1), 1447⟩,
    ⟨.both (.slice 24 8 5#8) (.slice 13 9 308#9), 1448⟩,
    ⟨.both (.slice 24 8 5#8) (.slice 13 9 300#9), 1449⟩,
    ⟨.both (.slice 24 8 5#8) (.slice 13 9 292#9), 1450⟩,
    ⟨.both (.slice 24 8 5#8) (.slice 10 12 3214#12), 1451⟩,
    ⟨.both (.slice 24 8 5#8) (.slice 10 12 3278#12), 1452⟩,
    ⟨.both (.slice 24 8 5#8) (.slice 10 12 3086#12), 1453⟩,
    ⟨.both (.slice 24 8 5#8) (.slice 10 12 3150#12), 1454⟩,
    ⟨.slice 0 32 623677440#32, 1455⟩,
    ⟨.both (.slice 24 8 37#8) (.both (.slice 10 12 1592#12) (.slice 4 1 0#1)), 1456⟩,
    ⟨.both (.slice 24 8 37#8) (.both (.slice 10 12 1656#12) (.slice 4 1 0#1)), 1457⟩,
    ⟨.slice 4 28 38899264#28, 1458⟩,
    ⟨.slice 4 28 38903552#28, 1459⟩,
    ⟨.both (.slice 9 23 1217608#23) (.slice 0 5 0#5), 1460⟩,
    ⟨.both (.slice 9 23 1215608#23) (.slice 4 1 0#1), 1461⟩,
    ⟨.both (.slice 9 23 1223800#23) (.slice 4 1 0#1), 1462⟩,
    ⟨.both (.slice 14 18 38211#18) (.both (.slice 9 1 0#1) (.slice 0 5 0#5)), 1463⟩,
    ⟨.both (.slice 14 18 37953#18) (.slice 9 1 0#1), 1464⟩,
    ⟨.both (.slice 14 18 38209#18) (.both (.slice 9 1 0#1) (.slice 4 1 0#1)), 1465⟩,
    ⟨.both (.slice 14 18 38465#18) (.slice 9 1 0#1), 1466⟩,
    ⟨.both (.slice 14 18 38721#18) (.both (.slice 9 1 0#1) (.slice 4 1 0#1)), 1467⟩,
    ⟨.both (.slice 20 12 592#12) (.both (.slice 14 2 1#2) (.both (.slice 9 1 0#1) (.slice 4 1
        0#1))), 1468⟩,
    ⟨.both (.slice 20 12 596#12) (.both (.slice 14 2 1#2) (.both (.slice 9 1 0#1) (.slice 4 1
        0#1))), 1469⟩,
    ⟨.both (.slice 20 12 592#12) (.both (.slice 14 2 1#2) (.both (.slice 9 1 0#1) (.slice 4 1
        1#1))), 1470⟩
  ]

noncomputable def actions (pc : Int) (w : BitVec 32) : List (SailM Unit) :=
  [
    (decode_ZIP1_Z_ZZ_Q (fld w 16 5) (fld w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_ZIP2_Z_ZZ_Q (fld w 16 5) (fld w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_UZP1_Z_ZZ_Q (fld w 16 5) (fld w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_UZP2_Z_ZZ_Q (fld w 16 5) (fld w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_CLASTA_R_P_Z__ (fld w 22 2) (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_CLASTB_R_P_Z__ (fld w 22 2) (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_CLASTA_V_P_Z__ (fld w 22 2) (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_CLASTB_V_P_Z__ (fld w 22 2) (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_CLASTA_Z_P_ZZ__ (fld w 22 2) (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_CLASTB_Z_P_ZZ__ (fld w 22 2) (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_COMPACT_Z_P_Z__ (fld w 22 2) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_SPLICE_Z_P_ZZ_Des (fld w 22 2) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_SPLICE_Z_P_ZZ_Con (fld w 22 2) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_EXT_Z_ZI_Des (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_EXT_Z_ZI_Con (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_CPY_Z_P_R__ (fld w 22 2) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_CPY_Z_P_V__ (fld w 22 2) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_DUP_Z_Zi__ (fld w 22 2) (fld w 16 5) (fld w 5 5) (fld w 0 5)),
    (decode_DUP_Z_R__ (fld w 22 2) (fld w 5 5) (fld w 0 5)),
    (decode_LASTA_R_P_Z__ (fld w 22 2) (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LASTB_R_P_Z__ (fld w 22 2) (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LASTA_V_P_Z__ (fld w 22 2) (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LASTB_V_P_Z__ (fld w 22 2) (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_PUNPKLO_P_P__ (fld w 16 1) (fld w 5 4) (fld w 0 4)),
    (decode_PUNPKHI_P_P__ (fld w 16 1) (fld w 5 4) (fld w 0 4)),
    (decode_REVW_Z_Z__ (fld w 22 2) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_REVH_Z_Z__ (fld w 22 2) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_REVB_Z_Z__ (fld w 22 2) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_UUNPKLO_Z_Z__ (fld w 22 2) (fld w 17 1) (fld w 16 1) (fld w 5 5) (fld w 0 5)),
    (decode_UUNPKHI_Z_Z__ (fld w 22 2) (fld w 17 1) (fld w 16 1) (fld w 5 5) (fld w 0 5)),
    (decode_SUNPKLO_Z_Z__ (fld w 22 2) (fld w 17 1) (fld w 16 1) (fld w 5 5) (fld w 0 5)),
    (decode_SUNPKHI_Z_Z__ (fld w 22 2) (fld w 17 1) (fld w 16 1) (fld w 5 5) (fld w 0 5)),
    (decode_SETFFR_F__ ()),
    (decode_PTRUE_P_S__ (fld w 22 2) (fld w 16 1) (fld w 5 5) (fld w 0 4)),
    (decode_PTRUES_P_S__ (fld w 22 2) (fld w 16 1) (fld w 5 5) (fld w 0 4)),
    (decode_PFALSE_P__ (fld w 22 1) (fld w 0 4)),
    (decode_RDFFR_P_F__ (fld w 22 1) (fld w 0 4)),
    (decode_WRFFR_F_P__ (fld w 5 4)),
    (decode_RDFFR_P_P_F__ (fld w 22 1) (fld w 5 4) (fld w 0 4)),
    (decode_RDFFRS_P_P_F__ (fld w 22 1) (fld w 5 4) (fld w 0 4)),
    (decode_PTEST__P_P__ (fld w 22 1) (fld w 10 4) (fld w 5 4)),
    (decode_BRKA_P_P_P__ (fld w 23 1) (fld w 22 1) (fld w 10 4) (fld w 5 4) (fld w 4 1) (fld w 0
        4)),
    (decode_BRKAS_P_P_P_Z (fld w 23 1) (fld w 22 1) (fld w 10 4) (fld w 5 4) (fld w 4 1) (fld w 0
        4)),
    (decode_BRKB_P_P_P__ (fld w 23 1) (fld w 22 1) (fld w 10 4) (fld w 5 4) (fld w 4 1) (fld w 0
        4)),
    (decode_BRKBS_P_P_P_Z (fld w 23 1) (fld w 22 1) (fld w 10 4) (fld w 5 4) (fld w 4 1) (fld w 0
        4)),
    (decode_AND_P_P_PP_Z (fld w 22 1) (fld w 16 4) (fld w 10 4) (fld w 5 4) (fld w 0 4)),
    (decode_ANDS_P_P_PP_Z (fld w 22 1) (fld w 16 4) (fld w 10 4) (fld w 5 4) (fld w 0 4)),
    (decode_BIC_P_P_PP_Z (fld w 22 1) (fld w 16 4) (fld w 10 4) (fld w 5 4) (fld w 0 4))
  ]

noncomputable def entries (pc : Int) (word : BitVec 32) : List Arm :=
  routes.zipWith (fun r a => ⟨r, a⟩) (actions pc word)

theorem entries_routes (pc : Int) (word : BitVec 32) :
    (entries pc word).map Arm.route = routes := by
  rfl

theorem exactSegment (pc : Int) (word : BitVec 32) :
    __DecodeA64_SVE__seg9 pc word = runSegment word (entries pc word) := by
  unfold __DecodeA64_SVE__seg9 entries routes actions
  simp (config := {decide := true}) only [List.zipWith, runSegment, fld, Guard.test,
    Sail.BitVec.extractLsb, BitVec.extractLsb, Sail.BitVec.castWidth_eq, Nat.reduceSub,
        Nat.reduceAdd,
    singletonSlice, BitVec.extractLsb'_eq_self, Bool.and_assoc, Bool.or_assoc] <;> rfl

end IsaWitness.ModelIface.Decode.Groups.SVE.S09
