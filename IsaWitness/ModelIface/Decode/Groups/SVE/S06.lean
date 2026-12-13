/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.SimdRouting

@[expose] public section

/-! Scratch probe: SVE segment 6 as a route table (D776). -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode.SimdRouting
set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.Groups.SVE.S06

def routes : List Route :=
  [
    ⟨.both (.slice 24 8 37#8) (.slice 9 13 5444#13), 1297⟩,
    ⟨.both (.slice 24 8 37#8) (.slice 9 13 5574#13), 1298⟩,
    ⟨.both (.slice 24 8 37#8) (.slice 9 13 5446#13), 1299⟩,
    ⟨.both (.slice 24 8 37#8) (.slice 9 13 5824#13), 1300⟩,
    ⟨.both (.slice 24 8 37#8) (.slice 9 13 5696#13), 1301⟩,
    ⟨.both (.slice 24 8 37#8) (.slice 9 13 5312#13), 1302⟩,
    ⟨.both (.slice 24 8 37#8) (.slice 9 13 5184#13), 1303⟩,
    ⟨.both (.slice 24 8 37#8) (.slice 9 13 5568#13), 1304⟩,
    ⟨.both (.slice 24 8 37#8) (.slice 9 13 5440#13), 1305⟩,
    ⟨.both (.slice 20 12 67#12) (.slice 10 6 57#6), 1306⟩,
    ⟨.both (.slice 20 12 71#12) (.slice 10 6 57#6), 1307⟩,
    ⟨.both (.slice 20 12 75#12) (.slice 10 6 57#6), 1308⟩,
    ⟨.both (.slice 20 12 79#12) (.slice 10 6 57#6), 1309⟩,
    ⟨.both (.slice 20 12 67#12) (.slice 10 6 56#6), 1310⟩,
    ⟨.both (.slice 20 12 71#12) (.slice 10 6 56#6), 1311⟩,
    ⟨.both (.slice 20 12 75#12) (.slice 10 6 56#6), 1312⟩,
    ⟨.both (.slice 20 12 79#12) (.slice 10 6 56#6), 1313⟩,
    ⟨.both (.slice 20 12 66#12) (.slice 10 6 61#6), 1314⟩,
    ⟨.both (.slice 20 12 70#12) (.slice 10 6 61#6), 1315⟩,
    ⟨.both (.slice 20 12 74#12) (.slice 10 6 61#6), 1316⟩,
    ⟨.both (.slice 20 12 78#12) (.slice 10 6 61#6), 1317⟩,
    ⟨.both (.slice 20 12 66#12) (.slice 10 6 60#6), 1318⟩,
    ⟨.both (.slice 20 12 70#12) (.slice 10 6 60#6), 1319⟩,
    ⟨.both (.slice 20 12 74#12) (.slice 10 6 60#6), 1320⟩,
    ⟨.both (.slice 20 12 78#12) (.slice 10 6 60#6), 1321⟩,
    ⟨.both (.slice 20 12 67#12) (.slice 10 6 61#6), 1322⟩,
    ⟨.both (.slice 20 12 71#12) (.slice 10 6 61#6), 1323⟩,
    ⟨.both (.slice 20 12 75#12) (.slice 10 6 61#6), 1324⟩,
    ⟨.both (.slice 20 12 79#12) (.slice 10 6 61#6), 1325⟩,
    ⟨.both (.slice 20 12 67#12) (.slice 10 6 60#6), 1326⟩,
    ⟨.both (.slice 20 12 71#12) (.slice 10 6 60#6), 1327⟩,
    ⟨.both (.slice 20 12 75#12) (.slice 10 6 60#6), 1328⟩,
    ⟨.both (.slice 20 12 79#12) (.slice 10 6 60#6), 1329⟩,
    ⟨.both (.slice 20 12 66#12) (.slice 10 6 63#6), 1330⟩,
    ⟨.both (.slice 20 12 70#12) (.slice 10 6 63#6), 1331⟩,
    ⟨.both (.slice 20 12 74#12) (.slice 10 6 63#6), 1332⟩,
    ⟨.both (.slice 20 12 78#12) (.slice 10 6 63#6), 1333⟩,
    ⟨.both (.slice 20 12 66#12) (.slice 10 6 62#6), 1334⟩,
    ⟨.both (.slice 20 12 70#12) (.slice 10 6 62#6), 1335⟩,
    ⟨.both (.slice 20 12 74#12) (.slice 10 6 62#6), 1336⟩
  ]

noncomputable def actions (pc : Int) (w : BitVec 32) : List (SailM Unit) :=
  [
    (decode_SQDECP_R_P_R_SX (fld w 22 2) (fld w 17 1) (fld w 16 1) (fld w 10 1) (fld w 5 4) (fld w 0
        5)),
    (decode_UQDECP_R_P_R_X (fld w 22 2) (fld w 17 1) (fld w 16 1) (fld w 10 1) (fld w 5 4) (fld w 0
        5)),
    (decode_SQDECP_R_P_R_X (fld w 22 2) (fld w 17 1) (fld w 16 1) (fld w 10 1) (fld w 5 4) (fld w 0
        5)),
    (decode_DECP_Z_P_Z__ (fld w 22 2) (fld w 16 1) (fld w 5 4) (fld w 0 5)),
    (decode_INCP_Z_P_Z__ (fld w 22 2) (fld w 16 1) (fld w 5 4) (fld w 0 5)),
    (decode_UQINCP_Z_P_Z__ (fld w 22 2) (fld w 17 1) (fld w 16 1) (fld w 5 4) (fld w 0 5)),
    (decode_SQINCP_Z_P_Z__ (fld w 22 2) (fld w 17 1) (fld w 16 1) (fld w 5 4) (fld w 0 5)),
    (decode_UQDECP_Z_P_Z__ (fld w 22 2) (fld w 17 1) (fld w 16 1) (fld w 5 4) (fld w 0 5)),
    (decode_SQDECP_Z_P_Z__ (fld w 22 2) (fld w 17 1) (fld w 16 1) (fld w 5 4) (fld w 0 5)),
    (decode_DECB_R_RS__ (fld w 22 2) (fld w 16 4) (fld w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_DECH_R_RS__ (fld w 22 2) (fld w 16 4) (fld w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_DECW_R_RS__ (fld w 22 2) (fld w 16 4) (fld w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_DECD_R_RS__ (fld w 22 2) (fld w 16 4) (fld w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_INCB_R_RS__ (fld w 22 2) (fld w 16 4) (fld w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_INCH_R_RS__ (fld w 22 2) (fld w 16 4) (fld w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_INCW_R_RS__ (fld w 22 2) (fld w 16 4) (fld w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_INCD_R_RS__ (fld w 22 2) (fld w 16 4) (fld w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_UQINCB_R_RS_UW (fld w 22 2) (fld w 20 1) (fld w 16 4) (fld w 11 1) (fld w 10 1) (fld w 5
        5) (fld w 0 5)),
    (decode_UQINCH_R_RS_UW (fld w 22 2) (fld w 20 1) (fld w 16 4) (fld w 11 1) (fld w 10 1) (fld w 5
        5) (fld w 0 5)),
    (decode_UQINCW_R_RS_UW (fld w 22 2) (fld w 20 1) (fld w 16 4) (fld w 11 1) (fld w 10 1) (fld w 5
        5) (fld w 0 5)),
    (decode_UQINCD_R_RS_UW (fld w 22 2) (fld w 20 1) (fld w 16 4) (fld w 11 1) (fld w 10 1) (fld w 5
        5) (fld w 0 5)),
    (decode_SQINCB_R_RS_SX (fld w 22 2) (fld w 20 1) (fld w 16 4) (fld w 11 1) (fld w 10 1) (fld w 5
        5) (fld w 0 5)),
    (decode_SQINCH_R_RS_SX (fld w 22 2) (fld w 20 1) (fld w 16 4) (fld w 11 1) (fld w 10 1) (fld w 5
        5) (fld w 0 5)),
    (decode_SQINCW_R_RS_SX (fld w 22 2) (fld w 20 1) (fld w 16 4) (fld w 11 1) (fld w 10 1) (fld w 5
        5) (fld w 0 5)),
    (decode_SQINCD_R_RS_SX (fld w 22 2) (fld w 20 1) (fld w 16 4) (fld w 11 1) (fld w 10 1) (fld w 5
        5) (fld w 0 5)),
    (decode_UQINCB_R_RS_X (fld w 22 2) (fld w 20 1) (fld w 16 4) (fld w 11 1) (fld w 10 1) (fld w 5
        5) (fld w 0 5)),
    (decode_UQINCH_R_RS_X (fld w 22 2) (fld w 20 1) (fld w 16 4) (fld w 11 1) (fld w 10 1) (fld w 5
        5) (fld w 0 5)),
    (decode_UQINCW_R_RS_X (fld w 22 2) (fld w 20 1) (fld w 16 4) (fld w 11 1) (fld w 10 1) (fld w 5
        5) (fld w 0 5)),
    (decode_UQINCD_R_RS_X (fld w 22 2) (fld w 20 1) (fld w 16 4) (fld w 11 1) (fld w 10 1) (fld w 5
        5) (fld w 0 5)),
    (decode_SQINCB_R_RS_X (fld w 22 2) (fld w 20 1) (fld w 16 4) (fld w 11 1) (fld w 10 1) (fld w 5
        5) (fld w 0 5)),
    (decode_SQINCH_R_RS_X (fld w 22 2) (fld w 20 1) (fld w 16 4) (fld w 11 1) (fld w 10 1) (fld w 5
        5) (fld w 0 5)),
    (decode_SQINCW_R_RS_X (fld w 22 2) (fld w 20 1) (fld w 16 4) (fld w 11 1) (fld w 10 1) (fld w 5
        5) (fld w 0 5)),
    (decode_SQINCD_R_RS_X (fld w 22 2) (fld w 20 1) (fld w 16 4) (fld w 11 1) (fld w 10 1) (fld w 5
        5) (fld w 0 5)),
    (decode_UQDECB_R_RS_UW (fld w 22 2) (fld w 20 1) (fld w 16 4) (fld w 11 1) (fld w 10 1) (fld w 5
        5) (fld w 0 5)),
    (decode_UQDECH_R_RS_UW (fld w 22 2) (fld w 20 1) (fld w 16 4) (fld w 11 1) (fld w 10 1) (fld w 5
        5) (fld w 0 5)),
    (decode_UQDECW_R_RS_UW (fld w 22 2) (fld w 20 1) (fld w 16 4) (fld w 11 1) (fld w 10 1) (fld w 5
        5) (fld w 0 5)),
    (decode_UQDECD_R_RS_UW (fld w 22 2) (fld w 20 1) (fld w 16 4) (fld w 11 1) (fld w 10 1) (fld w 5
        5) (fld w 0 5)),
    (decode_SQDECB_R_RS_SX (fld w 22 2) (fld w 20 1) (fld w 16 4) (fld w 11 1) (fld w 10 1) (fld w 5
        5) (fld w 0 5)),
    (decode_SQDECH_R_RS_SX (fld w 22 2) (fld w 20 1) (fld w 16 4) (fld w 11 1) (fld w 10 1) (fld w 5
        5) (fld w 0 5)),
    (decode_SQDECW_R_RS_SX (fld w 22 2) (fld w 20 1) (fld w 16 4) (fld w 11 1) (fld w 10 1) (fld w 5
        5) (fld w 0 5))
  ]

noncomputable def entries (pc : Int) (word : BitVec 32) : List Arm :=
  routes.zipWith (fun r a => ⟨r, a⟩) (actions pc word)

theorem entries_routes (pc : Int) (word : BitVec 32) :
    (entries pc word).map Arm.route = routes := by
  rfl

theorem exactSegment (pc : Int) (word : BitVec 32) :
    __DecodeA64_SVE__seg6 pc word = runSegment word (entries pc word) := by
  unfold __DecodeA64_SVE__seg6 entries routes actions
  simp (config := {decide := true}) only [List.zipWith, runSegment, fld, Guard.test,
    Sail.BitVec.extractLsb, BitVec.extractLsb, Sail.BitVec.castWidth_eq, Nat.reduceSub,
        Nat.reduceAdd,
    singletonSlice, BitVec.extractLsb'_eq_self, Bool.and_assoc, Bool.or_assoc] <;> rfl

end IsaWitness.ModelIface.Decode.Groups.SVE.S06
