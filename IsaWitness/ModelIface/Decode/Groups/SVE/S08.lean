/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.SimdRouting

@[expose] public section

/-! Scratch probe: SVE segment 8 as a route table (D776). -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode.SimdRouting
set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.Groups.SVE.S08

def routes : List Route :=
  [
    ⟨.both (.slice 24 8 4#8) (.slice 13 9 133#9), 1379⟩,
    ⟨.both (.slice 24 8 4#8) (.slice 13 9 149#9), 1380⟩,
    ⟨.both (.slice 24 8 4#8) (.slice 13 9 165#9), 1381⟩,
    ⟨.both (.slice 24 8 4#8) (.slice 13 9 209#9), 1382⟩,
    ⟨.both (.slice 24 8 4#8) (.slice 13 9 201#9), 1383⟩,
    ⟨.both (.slice 24 8 4#8) (.slice 13 9 193#9), 1384⟩,
    ⟨.both (.slice 24 8 4#8) (.slice 13 9 1#9), 1385⟩,
    ⟨.both (.slice 24 8 4#8) (.slice 13 9 9#9), 1386⟩,
    ⟨.both (.slice 24 8 4#8) (.slice 13 9 73#9), 1387⟩,
    ⟨.both (.slice 24 8 4#8) (.slice 13 9 65#9), 1388⟩,
    ⟨.both (.slice 24 8 4#8) (.slice 13 9 89#9), 1389⟩,
    ⟨.both (.slice 24 8 4#8) (.slice 13 9 81#9), 1390⟩,
    ⟨.both (.slice 24 8 4#8) (.both (.slice 21 1 1#1) (.slice 10 6 16#6)), 1391⟩,
    ⟨.both (.slice 24 8 4#8) (.both (.slice 21 1 1#1) (.slice 10 6 18#6)), 1392⟩,
    ⟨.both (.slice 24 8 4#8) (.both (.slice 21 1 1#1) (.slice 10 6 17#6)), 1393⟩,
    ⟨.both (.slice 24 8 4#8) (.both (.slice 21 1 1#1) (.slice 10 6 19#6)), 1394⟩,
    ⟨.slice 18 14 352#14, 1395⟩,
    ⟨.slice 18 14 336#14, 1396⟩,
    ⟨.slice 18 14 320#14, 1397⟩,
    ⟨.both (.slice 24 8 4#8) (.both (.slice 21 1 0#1) (.slice 13 3 6#3)), 1398⟩,
    ⟨.both (.slice 24 8 4#8) (.both (.slice 21 1 0#1) (.slice 13 3 7#3)), 1399⟩,
    ⟨.both (.slice 24 8 4#8) (.both (.slice 21 1 0#1) (.slice 13 3 2#3)), 1400⟩,
    ⟨.both (.slice 24 8 4#8) (.both (.slice 21 1 0#1) (.slice 13 3 3#3)), 1401⟩,
    ⟨.slice 10 22 67631#22, 1402⟩,
    ⟨.both (.slice 24 8 4#8) (.both (.slice 17 5 8#5) (.slice 13 3 1#3)), 1403⟩,
    ⟨.both (.slice 24 8 37#8) (.both (.slice 14 8 130#8) (.slice 9 1 0#1)), 1404⟩,
    ⟨.both (.slice 24 8 5#8) (.both (.slice 9 13 6688#13) (.slice 4 1 0#1)), 1405⟩,
    ⟨.both (.slice 24 8 5#8) (.both (.slice 20 2 2#2) (.both (.slice 9 7 40#7) (.slice 4 1
        0#1))), 1406⟩,
    ⟨.both (.slice 24 8 5#8) (.both (.slice 20 2 2#2) (.both (.slice 9 7 42#7) (.slice 4 1
        0#1))), 1407⟩,
    ⟨.both (.slice 24 8 5#8) (.both (.slice 20 2 2#2) (.both (.slice 9 7 36#7) (.slice 4 1
        0#1))), 1408⟩,
    ⟨.both (.slice 24 8 5#8) (.both (.slice 20 2 2#2) (.both (.slice 9 7 38#7) (.slice 4 1
        0#1))), 1409⟩,
    ⟨.both (.slice 24 8 5#8) (.both (.slice 20 2 2#2) (.both (.slice 9 7 32#7) (.slice 4 1
        0#1))), 1410⟩,
    ⟨.both (.slice 24 8 5#8) (.both (.slice 20 2 2#2) (.both (.slice 9 7 34#7) (.slice 4 1
        0#1))), 1411⟩,
    ⟨.both (.slice 24 8 5#8) (.slice 10 12 3598#12), 1412⟩,
    ⟨.both (.slice 24 8 5#8) (.both (.slice 21 1 1#1) (.slice 10 6 12#6)), 1413⟩,
    ⟨.both (.slice 24 8 5#8) (.both (.slice 21 1 1#1) (.slice 10 6 10#6)), 1414⟩,
    ⟨.both (.slice 24 8 5#8) (.both (.slice 21 1 1#1) (.slice 10 6 28#6)), 1415⟩,
    ⟨.both (.slice 24 8 5#8) (.both (.slice 21 1 1#1) (.slice 10 6 29#6)), 1416⟩,
    ⟨.both (.slice 24 8 5#8) (.both (.slice 21 1 1#1) (.slice 10 6 26#6)), 1417⟩,
    ⟨.both (.slice 24 8 5#8) (.both (.slice 21 1 1#1) (.slice 10 6 27#6)), 1418⟩,
    ⟨.both (.slice 24 8 5#8) (.both (.slice 21 1 1#1) (.slice 10 6 24#6)), 1419⟩,
    ⟨.both (.slice 24 8 5#8) (.both (.slice 21 1 1#1) (.slice 10 6 25#6)), 1420⟩,
    ⟨.both (.slice 21 11 45#11) (.slice 10 6 6#6), 1421⟩,
    ⟨.both (.slice 21 11 45#11) (.slice 10 6 7#6), 1422⟩
  ]

noncomputable def actions (pc : Int) (w : BitVec 32) : List (SailM Unit) :=
  [
    (decode_SXTB_Z_P_Z__ (fld w 22 2) (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_SXTH_Z_P_Z__ (fld w 22 2) (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_SXTW_Z_P_Z__ (fld w 22 2) (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_ANDV_R_P_Z__ (fld w 22 2) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_EORV_R_P_Z__ (fld w 22 2) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_ORV_R_P_Z__ (fld w 22 2) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_SADDV_R_P_Z__ (fld w 22 2) (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_UADDV_R_P_Z__ (fld w 22 2) (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_UMAXV_R_P_Z__ (fld w 22 2) (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_SMAXV_R_P_Z__ (fld w 22 2) (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_UMINV_R_P_Z__ (fld w 22 2) (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_SMINV_R_P_Z__ (fld w 22 2) (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_INDEX_Z_II__ (fld w 22 2) (fld w 16 5) (fld w 5 5) (fld w 0 5)),
    (decode_INDEX_Z_IR__ (fld w 22 2) (fld w 16 5) (fld w 5 5) (fld w 0 5)),
    (decode_INDEX_Z_RI__ (fld w 22 2) (fld w 16 5) (fld w 5 5) (fld w 0 5)),
    (decode_INDEX_Z_RR__ (fld w 22 2) (fld w 16 5) (fld w 5 5) (fld w 0 5)),
    (decode_AND_Z_ZI__ (fld w 5 13) (fld w 0 5)),
    (decode_EOR_Z_ZI__ (fld w 5 13) (fld w 0 5)),
    (decode_ORR_Z_ZI__ (fld w 5 13) (fld w 0 5)),
    (decode_MAD_Z_P_ZZZ__ (fld w 22 2) (fld w 16 5) (fld w 13 1) (fld w 10 3) (fld w 5 5) (fld w 0
        5)),
    (decode_MSB_Z_P_ZZZ__ (fld w 22 2) (fld w 16 5) (fld w 13 1) (fld w 10 3) (fld w 5 5) (fld w 0
        5)),
    (decode_MLA_Z_P_ZZZ__ (fld w 22 2) (fld w 16 5) (fld w 13 1) (fld w 10 3) (fld w 5 5) (fld w 0
        5)),
    (decode_MLS_Z_P_ZZZ__ (fld w 22 2) (fld w 16 5) (fld w 13 1) (fld w 10 3) (fld w 5 5) (fld w 0
        5)),
    (decode_MOVPRFX_Z_Z__ (fld w 5 5) (fld w 0 5)),
    (decode_MOVPRFX_Z_P_Z__ (fld w 22 2) (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_CNTP_R_P_P__ (fld w 22 2) (fld w 10 4) (fld w 5 4) (fld w 0 5)),
    (decode_REV_P_P__ (fld w 22 2) (fld w 5 4) (fld w 0 4)),
    (decode_TRN1_P_PP__ (fld w 22 2) (fld w 16 4) (fld w 10 1) (fld w 5 4) (fld w 0 4)),
    (decode_TRN2_P_PP__ (fld w 22 2) (fld w 16 4) (fld w 10 1) (fld w 5 4) (fld w 0 4)),
    (decode_UZP1_P_PP__ (fld w 22 2) (fld w 16 4) (fld w 10 1) (fld w 5 4) (fld w 0 4)),
    (decode_UZP2_P_PP__ (fld w 22 2) (fld w 16 4) (fld w 10 1) (fld w 5 4) (fld w 0 4)),
    (decode_ZIP1_P_PP__ (fld w 22 2) (fld w 16 4) (fld w 10 1) (fld w 5 4) (fld w 0 4)),
    (decode_ZIP2_P_PP__ (fld w 22 2) (fld w 16 4) (fld w 10 1) (fld w 5 4) (fld w 0 4)),
    (decode_REV_Z_Z__ (fld w 22 2) (fld w 5 5) (fld w 0 5)),
    (decode_TBL_Z_ZZ_1 (fld w 22 2) (fld w 16 5) (fld w 5 5) (fld w 0 5)),
    (decode_TBL_Z_ZZ_2 (fld w 22 2) (fld w 16 5) (fld w 5 5) (fld w 0 5)),
    (decode_TRN1_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_TRN2_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_UZP1_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_UZP2_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_ZIP1_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_ZIP2_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_TRN1_Z_ZZ_Q (fld w 16 5) (fld w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_TRN2_Z_ZZ_Q (fld w 16 5) (fld w 10 1) (fld w 5 5) (fld w 0 5))
  ]

noncomputable def entries (pc : Int) (word : BitVec 32) : List Arm :=
  routes.zipWith (fun r a => ⟨r, a⟩) (actions pc word)

theorem entries_routes (pc : Int) (word : BitVec 32) :
    (entries pc word).map Arm.route = routes := by
  rfl

theorem exactSegment (pc : Int) (word : BitVec 32) :
    __DecodeA64_SVE__seg8 pc word = runSegment word (entries pc word) := by
  unfold __DecodeA64_SVE__seg8 entries routes actions
  simp (config := {decide := true}) only [List.zipWith, runSegment, fld, Guard.test,
    Sail.BitVec.extractLsb, BitVec.extractLsb, Sail.BitVec.castWidth_eq, Nat.reduceSub,
        Nat.reduceAdd,
    singletonSlice, BitVec.extractLsb'_eq_self, Bool.and_assoc, Bool.or_assoc] <;> rfl

end IsaWitness.ModelIface.Decode.Groups.SVE.S08
