/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.SimdRouting

@[expose] public section

/-! Scratch probe: SVE segment 10 as a route table (D776). -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode.SimdRouting
set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.Groups.SVE.S10

def routes : List Route :=
  [
    ⟨.both (.slice 20 12 596#12) (.both (.slice 14 2 1#2) (.both (.slice 9 1 0#1) (.slice 4 1
        1#1))), 1471⟩,
    ⟨.both (.slice 20 12 592#12) (.both (.slice 14 2 1#2) (.both (.slice 9 1 1#1) (.slice 4 1
        0#1))), 1472⟩,
    ⟨.both (.slice 20 12 596#12) (.both (.slice 14 2 1#2) (.both (.slice 9 1 1#1) (.slice 4 1
        0#1))), 1473⟩,
    ⟨.both (.slice 20 12 600#12) (.both (.slice 14 2 1#2) (.both (.slice 9 1 1#1) (.slice 4 1
        1#1))), 1474⟩,
    ⟨.both (.slice 20 12 604#12) (.both (.slice 14 2 1#2) (.both (.slice 9 1 1#1) (.slice 4 1
        1#1))), 1475⟩,
    ⟨.both (.slice 20 12 600#12) (.both (.slice 14 2 1#2) (.both (.slice 9 1 1#1) (.slice 4 1
        0#1))), 1476⟩,
    ⟨.both (.slice 20 12 604#12) (.both (.slice 14 2 1#2) (.both (.slice 9 1 1#1) (.slice 4 1
        0#1))), 1477⟩,
    ⟨.both (.slice 20 12 600#12) (.both (.slice 14 2 1#2) (.both (.slice 9 1 0#1) (.slice 4 1
        1#1))), 1478⟩,
    ⟨.both (.slice 20 12 604#12) (.both (.slice 14 2 1#2) (.both (.slice 9 1 0#1) (.slice 4 1
        1#1))), 1479⟩,
    ⟨.both (.slice 20 12 600#12) (.both (.slice 14 2 1#2) (.both (.slice 9 1 0#1) (.slice 4 1
        0#1))), 1480⟩,
    ⟨.both (.slice 20 12 604#12) (.both (.slice 14 2 1#2) (.both (.slice 9 1 0#1) (.slice 4 1
        0#1))), 1481⟩,
    ⟨.both (.slice 20 12 592#12) (.both (.slice 14 2 1#2) (.both (.slice 9 1 1#1) (.slice 4 1
        1#1))), 1482⟩,
    ⟨.both (.slice 9 23 1223776#23) (.slice 4 1 0#1), 1483⟩,
    ⟨.both (.slice 24 8 37#8) (.both (.slice 9 13 3298#13) (.slice 4 1 0#1)), 1484⟩,
    ⟨.slice 11 21 38890#21, 1485⟩,
    ⟨.both (.slice 24 8 5#8) (.both (.slice 21 1 1#1) (.slice 14 2 3#2)), 1486⟩,
    ⟨.both (.slice 24 8 4#8) (.both (.slice 21 1 1#1) (.slice 10 6 39#6)), 1487⟩,
    ⟨.both (.slice 24 8 4#8) (.both (.slice 21 1 1#1) (.slice 10 6 37#6)), 1488⟩,
    ⟨.both (.slice 24 8 4#8) (.both (.slice 21 1 1#1) (.slice 10 6 36#6)), 1489⟩,
    ⟨.both (.slice 24 8 4#8) (.slice 13 9 36#9), 1490⟩,
    ⟨.both (.slice 24 8 4#8) (.slice 13 9 28#9), 1491⟩,
    ⟨.both (.slice 24 8 4#8) (.slice 13 9 12#9), 1492⟩,
    ⟨.both (.slice 24 8 4#8) (.slice 13 9 4#9), 1493⟩,
    ⟨.both (.slice 24 8 4#8) (.both (.slice 21 1 1#1) (.slice 10 6 35#6)), 1494⟩,
    ⟨.both (.slice 24 8 4#8) (.both (.slice 21 1 1#1) (.slice 10 6 33#6)), 1495⟩,
    ⟨.both (.slice 24 8 4#8) (.both (.slice 21 1 1#1) (.slice 10 6 32#6)), 1496⟩,
    ⟨.both (.slice 24 8 4#8) (.slice 13 9 220#9), 1497⟩,
    ⟨.both (.slice 24 8 4#8) (.slice 13 9 204#9), 1498⟩,
    ⟨.both (.slice 24 8 4#8) (.slice 13 9 196#9), 1499⟩,
    ⟨.both (.slice 24 8 4#8) (.slice 13 9 181#9), 1500⟩,
    ⟨.both (.slice 24 8 4#8) (.slice 13 9 197#9), 1501⟩,
    ⟨.both (.slice 24 8 4#8) (.slice 13 9 205#9), 1502⟩,
    ⟨.both (.slice 24 8 4#8) (.slice 13 9 221#9), 1503⟩,
    ⟨.both (.slice 24 8 4#8) (.slice 13 9 213#9), 1504⟩,
    ⟨.both (.slice 24 8 4#8) (.slice 13 9 229#9), 1505⟩,
    ⟨.both (.slice 24 8 4#8) (.slice 13 9 237#9), 1506⟩,
    ⟨.both (.slice 24 8 4#8) (.slice 13 9 189#9), 1507⟩,
    ⟨.both (.slice 24 8 4#8) (.slice 13 9 245#9), 1508⟩,
    ⟨.both (.slice 24 8 5#8) (.slice 13 9 316#9), 1509⟩,
    ⟨.both (.slice 24 8 4#8) (.both (.slice 21 1 1#1) (.slice 10 6 5#6)), 1510⟩,
    ⟨.both (.slice 24 8 4#8) (.both (.slice 21 1 1#1) (.slice 10 6 4#6)), 1511⟩
  ]

noncomputable def actions {real : Type} [Sail.SailReal real] (pc : Int) (w : BitVec
    32) : List (SailM Unit) :=
  [
    (decode_BICS_P_P_PP_Z (fld w 22 1) (fld w 16 4) (fld w 10 4) (fld w 5 4) (fld w 0 4)),
    (decode_EOR_P_P_PP_Z (fld w 22 1) (fld w 16 4) (fld w 10 4) (fld w 5 4) (fld w 0 4)),
    (decode_EORS_P_P_PP_Z (fld w 22 1) (fld w 16 4) (fld w 10 4) (fld w 5 4) (fld w 0 4)),
    (decode_NAND_P_P_PP_Z (fld w 22 1) (fld w 16 4) (fld w 10 4) (fld w 5 4) (fld w 0 4)),
    (decode_NANDS_P_P_PP_Z (fld w 22 1) (fld w 16 4) (fld w 10 4) (fld w 5 4) (fld w 0 4)),
    (decode_NOR_P_P_PP_Z (fld w 22 1) (fld w 16 4) (fld w 10 4) (fld w 5 4) (fld w 0 4)),
    (decode_NORS_P_P_PP_Z (fld w 22 1) (fld w 16 4) (fld w 10 4) (fld w 5 4) (fld w 0 4)),
    (decode_ORN_P_P_PP_Z (fld w 22 1) (fld w 16 4) (fld w 10 4) (fld w 5 4) (fld w 0 4)),
    (decode_ORNS_P_P_PP_Z (fld w 22 1) (fld w 16 4) (fld w 10 4) (fld w 5 4) (fld w 0 4)),
    (decode_ORR_P_P_PP_Z (fld w 22 1) (fld w 16 4) (fld w 10 4) (fld w 5 4) (fld w 0 4)),
    (decode_ORRS_P_P_PP_Z (fld w 22 1) (fld w 16 4) (fld w 10 4) (fld w 5 4) (fld w 0 4)),
    (decode_SEL_P_P_PP__ (fld w 22 1) (fld w 16 4) (fld w 10 4) (fld w 5 4) (fld w 0 4)),
    (decode_PFIRST_P_P_P__ (fld w 22 1) (fld w 5 4) (fld w 0 4)),
    (decode_PNEXT_P_P_P__ (fld w 22 2) (fld w 5 4) (fld w 0 4)),
    (decode_RDVL_R_I__ (fld w 5 6) (fld w 0 5)),
    (decode_SEL_Z_P_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 10 4) (fld w 5 5) (fld w 0 5)),
    (decode_LSL_Z_ZI__ (fld w 22 2) (fld w 19 2) (fld w 16 3) (fld w 5 5) (fld w 0 5)),
    (decode_LSR_Z_ZI__ (fld w 22 2) (fld w 19 2) (fld w 16 3) (fld w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_ASR_Z_ZI__ (fld w 22 2) (fld w 19 2) (fld w 16 3) (fld w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_ASRD_Z_P_ZI__ (fld w 22 2) (fld w 17 1) (fld w 16 1) (fld w 10 3) (fld w 8 2) (fld w 5
        3) (fld w 0 5)),
    (decode_LSL_Z_P_ZI__ (fld w 22 2) (fld w 17 1) (fld w 16 1) (fld w 10 3) (fld w 8 2) (fld w 5
        3) (fld w 0 5)),
    (decode_LSR_Z_P_ZI__ (fld w 22 2) (fld w 17 1) (fld w 16 1) (fld w 10 3) (fld w 8 2) (fld w 5
        3) (fld w 0 5)),
    (decode_ASR_Z_P_ZI__ (fld w 22 2) (fld w 17 1) (fld w 16 1) (fld w 10 3) (fld w 8 2) (fld w 5
        3) (fld w 0 5)),
    (decode_LSL_Z_ZW__ (fld w 22 2) (fld w 16 5) (fld w 5 5) (fld w 0 5)),
    (decode_LSR_Z_ZW__ (fld w 22 2) (fld w 16 5) (fld w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_ASR_Z_ZW__ (fld w 22 2) (fld w 16 5) (fld w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_LSL_Z_P_ZW__ (fld w 22 2) (fld w 18 1) (fld w 17 1) (fld w 16 1) (fld w 10 3) (fld w 5
        5) (fld w 0 5)),
    (decode_LSR_Z_P_ZW__ (fld w 22 2) (fld w 18 1) (fld w 17 1) (fld w 16 1) (fld w 10 3) (fld w 5
        5) (fld w 0 5)),
    (decode_ASR_Z_P_ZW__ (fld w 22 2) (fld w 18 1) (fld w 17 1) (fld w 16 1) (fld w 10 3) (fld w 5
        5) (fld w 0 5)),
    (decode_ABS_Z_P_Z__ (fld w 22 2) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_CLS_Z_P_Z__ (fld w 22 2) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_CLZ_Z_P_Z__ (fld w 22 2) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_CNOT_Z_P_Z__ (fld w 22 2) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_CNT_Z_P_Z__ (fld w 22 2) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_FABS_Z_P_Z__ (fld w 22 2) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_FNEG_Z_P_Z__ (fld w 22 2) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_NEG_Z_P_Z__ (fld w 22 2) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_NOT_Z_P_Z__ (fld w 22 2) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_RBIT_Z_P_Z__ (fld w 22 2) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_UQADD_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_SQADD_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 10 1) (fld w 5 5) (fld w 0 5))
  ]

noncomputable def entries {real : Type} [Sail.SailReal real] (pc : Int) (word : BitVec
    32) : List Arm :=
  routes.zipWith (fun r a => ⟨r, a⟩) (actions (real := real) pc word)

theorem entries_routes {real : Type} [Sail.SailReal real] (pc : Int) (word : BitVec 32) :
    (entries (real := real) pc word).map Arm.route = routes := by
  rfl

theorem exactSegment {real : Type} [Sail.SailReal real] (pc : Int) (word : BitVec 32) :
    __DecodeA64_SVE__seg10 (real := real) pc word = runSegment word (entries (real :=
        real) pc word) := by
  unfold __DecodeA64_SVE__seg10 entries routes actions
  simp (config := {decide := true}) only [List.zipWith, runSegment, fld, Guard.test,
    Sail.BitVec.extractLsb, BitVec.extractLsb, Sail.BitVec.castWidth_eq, Nat.reduceSub,
        Nat.reduceAdd,
    singletonSlice, BitVec.extractLsb'_eq_self, Bool.and_assoc, Bool.or_assoc] <;> rfl

end IsaWitness.ModelIface.Decode.Groups.SVE.S10
