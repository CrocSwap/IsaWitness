/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.SimdRouting

@[expose] public section

/-! Scratch probe: SVE segment 7 as a route table (D776). -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode.SimdRouting
set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.Groups.SVE.S07

def routes : List Route :=
  [
    ⟨.both (.slice 20 12 78#12) (.slice 10 6 62#6), 1337⟩,
    ⟨.both (.slice 20 12 67#12) (.slice 10 6 63#6), 1338⟩,
    ⟨.both (.slice 20 12 71#12) (.slice 10 6 63#6), 1339⟩,
    ⟨.both (.slice 20 12 75#12) (.slice 10 6 63#6), 1340⟩,
    ⟨.both (.slice 20 12 79#12) (.slice 10 6 63#6), 1341⟩,
    ⟨.both (.slice 20 12 67#12) (.slice 10 6 62#6), 1342⟩,
    ⟨.both (.slice 20 12 71#12) (.slice 10 6 62#6), 1343⟩,
    ⟨.both (.slice 20 12 75#12) (.slice 10 6 62#6), 1344⟩,
    ⟨.both (.slice 20 12 79#12) (.slice 10 6 62#6), 1345⟩,
    ⟨.both (.slice 20 12 66#12) (.slice 10 6 56#6), 1346⟩,
    ⟨.both (.slice 20 12 70#12) (.slice 10 6 56#6), 1347⟩,
    ⟨.both (.slice 20 12 74#12) (.slice 10 6 56#6), 1348⟩,
    ⟨.both (.slice 20 12 78#12) (.slice 10 6 56#6), 1349⟩,
    ⟨.both (.slice 20 12 71#12) (.slice 10 6 49#6), 1350⟩,
    ⟨.both (.slice 20 12 75#12) (.slice 10 6 49#6), 1351⟩,
    ⟨.both (.slice 20 12 79#12) (.slice 10 6 49#6), 1352⟩,
    ⟨.both (.slice 20 12 71#12) (.slice 10 6 48#6), 1353⟩,
    ⟨.both (.slice 20 12 75#12) (.slice 10 6 48#6), 1354⟩,
    ⟨.both (.slice 20 12 79#12) (.slice 10 6 48#6), 1355⟩,
    ⟨.both (.slice 20 12 70#12) (.slice 10 6 49#6), 1356⟩,
    ⟨.both (.slice 20 12 74#12) (.slice 10 6 49#6), 1357⟩,
    ⟨.both (.slice 20 12 78#12) (.slice 10 6 49#6), 1358⟩,
    ⟨.both (.slice 20 12 70#12) (.slice 10 6 48#6), 1359⟩,
    ⟨.both (.slice 20 12 74#12) (.slice 10 6 48#6), 1360⟩,
    ⟨.both (.slice 20 12 78#12) (.slice 10 6 48#6), 1361⟩,
    ⟨.both (.slice 20 12 70#12) (.slice 10 6 51#6), 1362⟩,
    ⟨.both (.slice 20 12 74#12) (.slice 10 6 51#6), 1363⟩,
    ⟨.both (.slice 20 12 78#12) (.slice 10 6 51#6), 1364⟩,
    ⟨.both (.slice 20 12 70#12) (.slice 10 6 50#6), 1365⟩,
    ⟨.both (.slice 20 12 74#12) (.slice 10 6 50#6), 1366⟩,
    ⟨.both (.slice 20 12 78#12) (.slice 10 6 50#6), 1367⟩,
    ⟨.both (.slice 23 9 75#9) (.both (.slice 21 1 1#1) (.both (.slice 10 6 8#6) (.slice 0 5
        0#5))), 1368⟩,
    ⟨.both (.slice 23 9 75#9) (.both (.slice 21 1 1#1) (.both (.slice 10 6 8#6) (.slice 0 5
        16#5))), 1369⟩,
    ⟨.both (.slice 24 8 37#8) (.slice 13 9 462#9), 1370⟩,
    ⟨.both (.slice 24 8 5#8) (.both (.slice 20 2 1#2) (.slice 13 3 6#3)), 1371⟩,
    ⟨.both (.slice 24 8 37#8) (.slice 14 8 227#8), 1372⟩,
    ⟨.both (.slice 24 8 5#8) (.both (.slice 20 2 1#2) (.slice 14 2 1#2)), 1373⟩,
    ⟨.both (.slice 24 8 5#8) (.both (.slice 20 2 1#2) (.slice 14 2 0#2)), 1374⟩,
    ⟨.slice 18 14 368#14, 1375⟩,
    ⟨.both (.slice 24 8 4#8) (.slice 13 9 141#9), 1376⟩,
    ⟨.both (.slice 24 8 4#8) (.slice 13 9 157#9), 1377⟩,
    ⟨.both (.slice 24 8 4#8) (.slice 13 9 173#9), 1378⟩
  ]

noncomputable def actions (pc : Int) (w : BitVec 32) : List (SailM Unit) :=
  [
    (decode_SQDECD_R_RS_SX (fld w 22 2) (fld w 20 1) (fld w 16 4) (fld w 11 1) (fld w 10 1) (fld w 5
        5) (fld w 0 5)),
    (decode_UQDECB_R_RS_X (fld w 22 2) (fld w 20 1) (fld w 16 4) (fld w 11 1) (fld w 10 1) (fld w 5
        5) (fld w 0 5)),
    (decode_UQDECH_R_RS_X (fld w 22 2) (fld w 20 1) (fld w 16 4) (fld w 11 1) (fld w 10 1) (fld w 5
        5) (fld w 0 5)),
    (decode_UQDECW_R_RS_X (fld w 22 2) (fld w 20 1) (fld w 16 4) (fld w 11 1) (fld w 10 1) (fld w 5
        5) (fld w 0 5)),
    (decode_UQDECD_R_RS_X (fld w 22 2) (fld w 20 1) (fld w 16 4) (fld w 11 1) (fld w 10 1) (fld w 5
        5) (fld w 0 5)),
    (decode_SQDECB_R_RS_X (fld w 22 2) (fld w 20 1) (fld w 16 4) (fld w 11 1) (fld w 10 1) (fld w 5
        5) (fld w 0 5)),
    (decode_SQDECH_R_RS_X (fld w 22 2) (fld w 20 1) (fld w 16 4) (fld w 11 1) (fld w 10 1) (fld w 5
        5) (fld w 0 5)),
    (decode_SQDECW_R_RS_X (fld w 22 2) (fld w 20 1) (fld w 16 4) (fld w 11 1) (fld w 10 1) (fld w 5
        5) (fld w 0 5)),
    (decode_SQDECD_R_RS_X (fld w 22 2) (fld w 20 1) (fld w 16 4) (fld w 11 1) (fld w 10 1) (fld w 5
        5) (fld w 0 5)),
    (decode_CNTB_R_S__ (fld w 22 2) (fld w 16 4) (fld w 5 5) (fld w 0 5)),
    (decode_CNTH_R_S__ (fld w 22 2) (fld w 16 4) (fld w 5 5) (fld w 0 5)),
    (decode_CNTW_R_S__ (fld w 22 2) (fld w 16 4) (fld w 5 5) (fld w 0 5)),
    (decode_CNTD_R_S__ (fld w 22 2) (fld w 16 4) (fld w 5 5) (fld w 0 5)),
    (decode_DECH_Z_ZS__ (fld w 22 2) (fld w 16 4) (fld w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_DECW_Z_ZS__ (fld w 22 2) (fld w 16 4) (fld w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_DECD_Z_ZS__ (fld w 22 2) (fld w 16 4) (fld w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_INCH_Z_ZS__ (fld w 22 2) (fld w 16 4) (fld w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_INCW_Z_ZS__ (fld w 22 2) (fld w 16 4) (fld w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_INCD_Z_ZS__ (fld w 22 2) (fld w 16 4) (fld w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_UQINCH_Z_ZS__ (fld w 22 2) (fld w 16 4) (fld w 11 1) (fld w 10 1) (fld w 5 5) (fld w 0
        5)),
    (decode_UQINCW_Z_ZS__ (fld w 22 2) (fld w 16 4) (fld w 11 1) (fld w 10 1) (fld w 5 5) (fld w 0
        5)),
    (decode_UQINCD_Z_ZS__ (fld w 22 2) (fld w 16 4) (fld w 11 1) (fld w 10 1) (fld w 5 5) (fld w 0
        5)),
    (decode_SQINCH_Z_ZS__ (fld w 22 2) (fld w 16 4) (fld w 11 1) (fld w 10 1) (fld w 5 5) (fld w 0
        5)),
    (decode_SQINCW_Z_ZS__ (fld w 22 2) (fld w 16 4) (fld w 11 1) (fld w 10 1) (fld w 5 5) (fld w 0
        5)),
    (decode_SQINCD_Z_ZS__ (fld w 22 2) (fld w 16 4) (fld w 11 1) (fld w 10 1) (fld w 5 5) (fld w 0
        5)),
    (decode_UQDECH_Z_ZS__ (fld w 22 2) (fld w 16 4) (fld w 11 1) (fld w 10 1) (fld w 5 5) (fld w 0
        5)),
    (decode_UQDECW_Z_ZS__ (fld w 22 2) (fld w 16 4) (fld w 11 1) (fld w 10 1) (fld w 5 5) (fld w 0
        5)),
    (decode_UQDECD_Z_ZS__ (fld w 22 2) (fld w 16 4) (fld w 11 1) (fld w 10 1) (fld w 5 5) (fld w 0
        5)),
    (decode_SQDECH_Z_ZS__ (fld w 22 2) (fld w 16 4) (fld w 11 1) (fld w 10 1) (fld w 5 5) (fld w 0
        5)),
    (decode_SQDECW_Z_ZS__ (fld w 22 2) (fld w 16 4) (fld w 11 1) (fld w 10 1) (fld w 5 5) (fld w 0
        5)),
    (decode_SQDECD_Z_ZS__ (fld w 22 2) (fld w 16 4) (fld w 11 1) (fld w 10 1) (fld w 5 5) (fld w 0
        5)),
    (decode_CTERMEQ_RR__ (fld w 22 1) (fld w 16 5) (fld w 5 5) (fld w 4 1)),
    (decode_CTERMNE_RR__ (fld w 22 1) (fld w 16 5) (fld w 5 5) (fld w 4 1)),
    (decode_FDUP_Z_I__ (fld w 22 2) (fld w 5 8) (fld w 0 5)),
    (decode_FCPY_Z_P_I__ (fld w 22 2) (fld w 16 4) (fld w 5 8) (fld w 0 5)),
    (decode_DUP_Z_I__ (fld w 22 2) (fld w 13 1) (fld w 5 8) (fld w 0 5)),
    (decode_CPY_Z_P_I__ (fld w 22 2) (fld w 16 4) (fld w 14 1) (fld w 13 1) (fld w 5 8) (fld w 0
        5)),
    (decode_CPY_Z_O_I__ (fld w 22 2) (fld w 16 4) (fld w 14 1) (fld w 13 1) (fld w 5 8) (fld w 0
        5)),
    (decode_DUPM_Z_I__ (fld w 5 13) (fld w 0 5)),
    (decode_UXTB_Z_P_Z__ (fld w 22 2) (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_UXTH_Z_P_Z__ (fld w 22 2) (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_UXTW_Z_P_Z__ (fld w 22 2) (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0 5))
  ]

noncomputable def entries (pc : Int) (word : BitVec 32) : List Arm :=
  routes.zipWith (fun r a => ⟨r, a⟩) (actions pc word)

theorem entries_routes (pc : Int) (word : BitVec 32) :
    (entries pc word).map Arm.route = routes := by
  rfl

theorem exactSegment (pc : Int) (word : BitVec 32) :
    __DecodeA64_SVE__seg7 pc word = runSegment word (entries pc word) := by
  unfold __DecodeA64_SVE__seg7 entries routes actions
  simp (config := {decide := true}) only [List.zipWith, runSegment, fld, Guard.test,
    Sail.BitVec.extractLsb, BitVec.extractLsb, Sail.BitVec.castWidth_eq, Nat.reduceSub,
        Nat.reduceAdd,
    singletonSlice, BitVec.extractLsb'_eq_self, Bool.and_assoc, Bool.or_assoc] <;> rfl

end IsaWitness.ModelIface.Decode.Groups.SVE.S07
