/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.SimdRouting

@[expose] public section

/-! Scratch probe: SVE segment 5 as a route table (D776). -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode.SimdRouting
set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.Groups.SVE.S05

def routes : List Route :=
  [
    ⟨.both (.slice 24 8 37#8) (.both (.slice 21 1 0#1) (.both (.slice 13 3 4#3) (.slice 4 1
        0#1))), 1264⟩,
    ⟨.both (.slice 24 8 37#8) (.both (.slice 21 1 0#1) (.both (.slice 13 3 4#3) (.slice 4 1
        1#1))), 1265⟩,
    ⟨.both (.slice 24 8 36#8) (.both (.slice 21 1 1#1) (.both (.slice 13 1 0#1) (.slice 4 1
        0#1))), 1266⟩,
    ⟨.both (.slice 24 8 36#8) (.both (.slice 21 1 1#1) (.both (.slice 13 1 0#1) (.slice 4 1
        1#1))), 1267⟩,
    ⟨.both (.slice 24 8 36#8) (.both (.slice 21 1 1#1) (.both (.slice 13 1 1#1) (.slice 4 1
        0#1))), 1268⟩,
    ⟨.both (.slice 24 8 36#8) (.both (.slice 21 1 1#1) (.both (.slice 13 1 1#1) (.slice 4 1
        1#1))), 1269⟩,
    ⟨.both (.slice 24 8 37#8) (.both (.slice 21 1 0#1) (.both (.slice 13 3 0#3) (.slice 4 1
        0#1))), 1270⟩,
    ⟨.both (.slice 24 8 37#8) (.both (.slice 21 1 0#1) (.both (.slice 13 3 0#3) (.slice 4 1
        1#1))), 1271⟩,
    ⟨.both (.slice 24 8 37#8) (.both (.slice 21 1 0#1) (.both (.slice 13 3 1#3) (.slice 4 1
        0#1))), 1272⟩,
    ⟨.both (.slice 24 8 37#8) (.both (.slice 21 1 0#1) (.both (.slice 13 3 1#3) (.slice 4 1
        1#1))), 1273⟩,
    ⟨.both (.slice 24 8 36#8) (.both (.slice 21 1 0#1) (.both (.slice 13 3 1#3) (.slice 4 1
        0#1))), 1274⟩,
    ⟨.both (.slice 24 8 36#8) (.both (.slice 21 1 0#1) (.both (.slice 13 3 1#3) (.slice 4 1
        1#1))), 1275⟩,
    ⟨.both (.slice 24 8 36#8) (.both (.slice 21 1 0#1) (.both (.slice 13 3 6#3) (.slice 4 1
        0#1))), 1276⟩,
    ⟨.both (.slice 24 8 36#8) (.both (.slice 21 1 0#1) (.both (.slice 13 3 6#3) (.slice 4 1
        1#1))), 1277⟩,
    ⟨.both (.slice 24 8 36#8) (.both (.slice 21 1 0#1) (.both (.slice 13 3 7#3) (.slice 4 1
        0#1))), 1278⟩,
    ⟨.both (.slice 24 8 36#8) (.both (.slice 21 1 0#1) (.both (.slice 13 3 7#3) (.slice 4 1
        1#1))), 1279⟩,
    ⟨.both (.slice 24 8 36#8) (.both (.slice 21 1 0#1) (.both (.slice 13 3 2#3) (.slice 4 1
        0#1))), 1280⟩,
    ⟨.both (.slice 24 8 36#8) (.both (.slice 21 1 0#1) (.both (.slice 13 3 2#3) (.slice 4 1
        1#1))), 1281⟩,
    ⟨.both (.slice 24 8 36#8) (.both (.slice 21 1 0#1) (.both (.slice 13 3 3#3) (.slice 4 1
        0#1))), 1282⟩,
    ⟨.both (.slice 24 8 36#8) (.both (.slice 21 1 0#1) (.both (.slice 13 3 3#3) (.slice 4 1
        1#1))), 1283⟩,
    ⟨.both (.slice 24 8 36#8) (.both (.slice 21 1 0#1) (.both (.slice 13 3 5#3) (.slice 4 1
        0#1))), 1284⟩,
    ⟨.both (.slice 24 8 36#8) (.both (.slice 21 1 0#1) (.both (.slice 13 3 5#3) (.slice 4 1
        1#1))), 1285⟩,
    ⟨.both (.slice 24 8 36#8) (.both (.slice 21 1 0#1) (.both (.slice 13 3 4#3) (.slice 4 1
        0#1))), 1286⟩,
    ⟨.both (.slice 24 8 36#8) (.both (.slice 21 1 0#1) (.both (.slice 13 3 4#3) (.slice 4 1
        1#1))), 1287⟩,
    ⟨.both (.slice 24 8 36#8) (.both (.slice 21 1 0#1) (.both (.slice 13 3 0#3) (.slice 4 1
        0#1))), 1288⟩,
    ⟨.both (.slice 24 8 36#8) (.both (.slice 21 1 0#1) (.both (.slice 13 3 0#3) (.slice 4 1
        1#1))), 1289⟩,
    ⟨.both (.slice 24 8 37#8) (.slice 9 13 5828#13), 1290⟩,
    ⟨.both (.slice 24 8 37#8) (.slice 9 13 5700#13), 1291⟩,
    ⟨.both (.slice 24 8 37#8) (.slice 9 13 5316#13), 1292⟩,
    ⟨.both (.slice 24 8 37#8) (.slice 9 13 5188#13), 1293⟩,
    ⟨.both (.slice 24 8 37#8) (.slice 9 13 5318#13), 1294⟩,
    ⟨.both (.slice 24 8 37#8) (.slice 9 13 5190#13), 1295⟩,
    ⟨.both (.slice 24 8 37#8) (.slice 9 13 5572#13), 1296⟩
  ]

noncomputable def actions (pc : Int) (w : BitVec 32) : List (SailM Unit) :=
  [
    (decode_CMPEQ_P_P_ZI__ (fld w 22 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld w 0
        4)),
    (decode_CMPNE_P_P_ZI__ (fld w 22 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld w 0
        4)),
    (decode_CMPHS_P_P_ZI__ (fld w 22 2) (fld w 14 7) (fld w 13 1) (fld w 10 3) (fld w 5 5) (fld w 4
        1) (fld w 0 4)),
    (decode_CMPHI_P_P_ZI__ (fld w 22 2) (fld w 14 7) (fld w 13 1) (fld w 10 3) (fld w 5 5) (fld w 4
        1) (fld w 0 4)),
    (decode_CMPLO_P_P_ZI__ (fld w 22 2) (fld w 14 7) (fld w 13 1) (fld w 10 3) (fld w 5 5) (fld w 4
        1) (fld w 0 4)),
    (decode_CMPLS_P_P_ZI__ (fld w 22 2) (fld w 14 7) (fld w 13 1) (fld w 10 3) (fld w 5 5) (fld w 4
        1) (fld w 0 4)),
    (decode_CMPGE_P_P_ZI__ (fld w 22 2) (fld w 16 5) (fld w 13 1) (fld w 10 3) (fld w 5 5) (fld w 4
        1) (fld w 0 4)),
    (decode_CMPGT_P_P_ZI__ (fld w 22 2) (fld w 16 5) (fld w 13 1) (fld w 10 3) (fld w 5 5) (fld w 4
        1) (fld w 0 4)),
    (decode_CMPLT_P_P_ZI__ (fld w 22 2) (fld w 16 5) (fld w 13 1) (fld w 10 3) (fld w 5 5) (fld w 4
        1) (fld w 0 4)),
    (decode_CMPLE_P_P_ZI__ (fld w 22 2) (fld w 16 5) (fld w 13 1) (fld w 10 3) (fld w 5 5) (fld w 4
        1) (fld w 0 4)),
    (decode_CMPEQ_P_P_ZW__ (fld w 22 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld w 0
        4)),
    (decode_CMPNE_P_P_ZW__ (fld w 22 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld w 0
        4)),
    (decode_CMPHS_P_P_ZW__ (fld w 22 2) (fld w 16 5) (fld w 15 1) (fld w 13 1) (fld w 10 3) (fld w 5
        5) (fld w 4 1) (fld w 0 4)),
    (decode_CMPHI_P_P_ZW__ (fld w 22 2) (fld w 16 5) (fld w 15 1) (fld w 13 1) (fld w 10 3) (fld w 5
        5) (fld w 4 1) (fld w 0 4)),
    (decode_CMPLO_P_P_ZW__ (fld w 22 2) (fld w 16 5) (fld w 15 1) (fld w 13 1) (fld w 10 3) (fld w 5
        5) (fld w 4 1) (fld w 0 4)),
    (decode_CMPLS_P_P_ZW__ (fld w 22 2) (fld w 16 5) (fld w 15 1) (fld w 13 1) (fld w 10 3) (fld w 5
        5) (fld w 4 1) (fld w 0 4)),
    (decode_CMPGE_P_P_ZW__ (fld w 22 2) (fld w 16 5) (fld w 15 1) (fld w 13 1) (fld w 10 3) (fld w 5
        5) (fld w 4 1) (fld w 0 4)),
    (decode_CMPGT_P_P_ZW__ (fld w 22 2) (fld w 16 5) (fld w 15 1) (fld w 13 1) (fld w 10 3) (fld w 5
        5) (fld w 4 1) (fld w 0 4)),
    (decode_CMPLT_P_P_ZW__ (fld w 22 2) (fld w 16 5) (fld w 15 1) (fld w 13 1) (fld w 10 3) (fld w 5
        5) (fld w 4 1) (fld w 0 4)),
    (decode_CMPLE_P_P_ZW__ (fld w 22 2) (fld w 16 5) (fld w 15 1) (fld w 13 1) (fld w 10 3) (fld w 5
        5) (fld w 4 1) (fld w 0 4)),
    (decode_CMPEQ_P_P_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld w 0
        4)),
    (decode_CMPNE_P_P_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld w 0
        4)),
    (decode_CMPGE_P_P_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld w 0
        4)),
    (decode_CMPGT_P_P_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld w 0
        4)),
    (decode_CMPHS_P_P_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld w 0
        4)),
    (decode_CMPHI_P_P_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 4 1) (fld w 0
        4)),
    (decode_DECP_R_P_R__ (fld w 22 2) (fld w 16 1) (fld w 5 4) (fld w 0 5)),
    (decode_INCP_R_P_R__ (fld w 22 2) (fld w 16 1) (fld w 5 4) (fld w 0 5)),
    (decode_UQINCP_R_P_R_UW (fld w 22 2) (fld w 17 1) (fld w 16 1) (fld w 10 1) (fld w 5 4) (fld w 0
        5)),
    (decode_SQINCP_R_P_R_SX (fld w 22 2) (fld w 17 1) (fld w 16 1) (fld w 10 1) (fld w 5 4) (fld w 0
        5)),
    (decode_UQINCP_R_P_R_X (fld w 22 2) (fld w 17 1) (fld w 16 1) (fld w 10 1) (fld w 5 4) (fld w 0
        5)),
    (decode_SQINCP_R_P_R_X (fld w 22 2) (fld w 17 1) (fld w 16 1) (fld w 10 1) (fld w 5 4) (fld w 0
        5)),
    (decode_UQDECP_R_P_R_UW (fld w 22 2) (fld w 17 1) (fld w 16 1) (fld w 10 1) (fld w 5 4) (fld w 0
        5))
  ]

noncomputable def entries (pc : Int) (word : BitVec 32) : List Arm :=
  routes.zipWith (fun r a => ⟨r, a⟩) (actions pc word)

theorem entries_routes (pc : Int) (word : BitVec 32) :
    (entries pc word).map Arm.route = routes := by
  rfl

theorem exactSegment (pc : Int) (word : BitVec 32) :
    __DecodeA64_SVE__seg5 pc word = runSegment word (entries pc word) := by
  unfold __DecodeA64_SVE__seg5 entries routes actions
  simp (config := {decide := true}) only [List.zipWith, runSegment, fld, Guard.test,
    Sail.BitVec.extractLsb, BitVec.extractLsb, Sail.BitVec.castWidth_eq, Nat.reduceSub,
        Nat.reduceAdd,
    singletonSlice, BitVec.extractLsb'_eq_self, Bool.and_assoc, Bool.or_assoc] <;> rfl

end IsaWitness.ModelIface.Decode.Groups.SVE.S05
