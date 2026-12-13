/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.SimdRouting

@[expose] public section

/-! Scratch probe: SVE segment 11 as a route table (D776). -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode.SimdRouting
set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.Groups.SVE.S11

def routes : List Route :=
  [
    ⟨.both (.slice 24 8 4#8) (.both (.slice 21 1 1#1) (.slice 10 6 7#6)), 1512⟩,
    ⟨.both (.slice 24 8 4#8) (.both (.slice 21 1 1#1) (.slice 10 6 6#6)), 1513⟩,
    ⟨.both (.slice 24 8 37#8) (.slice 14 8 151#8), 1514⟩,
    ⟨.both (.slice 24 8 37#8) (.slice 14 8 147#8), 1515⟩,
    ⟨.both (.slice 24 8 37#8) (.slice 14 8 159#8), 1516⟩,
    ⟨.both (.slice 24 8 37#8) (.slice 14 8 155#8), 1517⟩,
    ⟨.both (.slice 20 12 592#12) (.both (.slice 14 2 3#2) (.both (.slice 9 1 0#1) (.slice 4 1
        0#1))), 1518⟩,
    ⟨.both (.slice 20 12 596#12) (.both (.slice 14 2 3#2) (.both (.slice 9 1 0#1) (.slice 4 1
        0#1))), 1519⟩,
    ⟨.both (.slice 20 12 592#12) (.both (.slice 14 2 3#2) (.both (.slice 9 1 0#1) (.slice 4 1
        1#1))), 1520⟩,
    ⟨.both (.slice 20 12 596#12) (.both (.slice 14 2 3#2) (.both (.slice 9 1 0#1) (.slice 4 1
        1#1))), 1521⟩,
    ⟨.both (.slice 14 18 37985#18) (.both (.slice 9 1 0#1) (.slice 4 1 0#1)), 1522⟩,
    ⟨.both (.slice 14 18 38241#18) (.both (.slice 9 1 0#1) (.slice 4 1 0#1)), 1523⟩,
    ⟨.both (.slice 24 8 5#8) (.slice 10 12 3342#12), 1524⟩,
    ⟨.both (.slice 24 8 5#8) (.slice 10 12 2318#12), 1525⟩,
    ⟨.both (.slice 24 8 68#8) (.both (.slice 21 1 0#1) (.slice 10 6 0#6)), 1526⟩,
    ⟨.both (.slice 21 11 549#11) (.slice 10 6 0#6), 1527⟩,
    ⟨.both (.slice 21 11 551#11) (.slice 10 6 0#6), 1528⟩,
    ⟨.both (.slice 24 8 68#8) (.both (.slice 21 1 0#1) (.slice 10 6 1#6)), 1529⟩,
    ⟨.both (.slice 21 11 549#11) (.slice 10 6 1#6), 1530⟩,
    ⟨.both (.slice 21 11 551#11) (.slice 10 6 1#6), 1531⟩,
    ⟨.both (.slice 21 11 548#11) (.slice 10 6 30#6), 1532⟩,
    ⟨.both (.slice 21 11 549#11) (.slice 10 6 6#6), 1533⟩,
    ⟨.both (.slice 21 11 549#11) (.slice 10 6 7#6), 1534⟩,
    ⟨.both (.slice 21 11 544#11) (.slice 10 6 50#6), 1535⟩,
    ⟨.both (.slice 21 11 548#11) (.slice 10 6 50#6), 1536⟩,
    ⟨.both (.slice 21 11 544#11) (.slice 10 6 51#6), 1537⟩,
    ⟨.both (.slice 21 11 548#11) (.slice 10 6 51#6), 1538⟩,
    ⟨.both (.slice 24 8 68#8) (.slice 13 9 69#9), 1539⟩,
    ⟨.both (.slice 24 8 68#8) (.slice 13 9 77#9), 1540⟩,
    ⟨.both (.slice 24 8 4#8) (.both (.slice 21 1 1#1) (.slice 10 6 28#6)), 1541⟩,
    ⟨.both (.slice 24 8 4#8) (.both (.slice 21 1 1#1) (.slice 10 6 29#6)), 1542⟩,
    ⟨.both (.slice 24 8 68#8) (.both (.slice 21 1 0#1) (.slice 10 6 28#6)), 1543⟩,
    ⟨.both (.slice 24 8 68#8) (.both (.slice 21 1 0#1) (.slice 10 6 29#6)), 1544⟩,
    ⟨.both (.slice 24 8 68#8) (.slice 13 9 141#9), 1545⟩,
    ⟨.both (.slice 24 8 68#8) (.slice 13 9 173#9), 1546⟩,
    ⟨.both (.slice 24 8 68#8) (.slice 13 9 165#9), 1547⟩,
    ⟨.both (.slice 24 8 68#8) (.slice 13 9 189#9), 1548⟩,
    ⟨.both (.slice 24 8 68#8) (.slice 13 9 181#9), 1549⟩,
    ⟨.both (.slice 24 8 68#8) (.slice 13 9 37#9), 1550⟩,
    ⟨.both (.slice 24 8 68#8) (.slice 13 9 45#9), 1551⟩,
    ⟨.both (.slice 23 9 138#9) (.both (.slice 21 1 1#1) (.slice 10 6 4#6)), 1552⟩,
    ⟨.both (.slice 23 9 138#9) (.both (.slice 21 1 1#1) (.slice 10 6 5#6)), 1553⟩
  ]

noncomputable def actions (pc : Int) (w : BitVec 32) : List (SailM Unit) :=
  [
    (decode_UQSUB_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_SQSUB_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_UQADD_Z_ZI__ (fld w 22 2) (fld w 16 1) (fld w 13 1) (fld w 5 8) (fld w 0 5)),
    (decode_SQADD_Z_ZI__ (fld w 22 2) (fld w 16 1) (fld w 13 1) (fld w 5 8) (fld w 0 5)),
    (decode_UQSUB_Z_ZI__ (fld w 22 2) (fld w 16 1) (fld w 13 1) (fld w 5 8) (fld w 0 5)),
    (decode_SQSUB_Z_ZI__ (fld w 22 2) (fld w 16 1) (fld w 13 1) (fld w 5 8) (fld w 0 5)),
    (decode_BRKPA_P_P_PP__ (fld w 22 1) (fld w 16 4) (fld w 10 4) (fld w 5 4) (fld w 4 1) (fld w 0
        4)),
    (decode_BRKPAS_P_P_PP__ (fld w 22 1) (fld w 16 4) (fld w 10 4) (fld w 5 4) (fld w 4 1) (fld w 0
        4)),
    (decode_BRKPB_P_P_PP__ (fld w 22 1) (fld w 16 4) (fld w 10 4) (fld w 5 4) (fld w 4 1) (fld w 0
        4)),
    (decode_BRKPBS_P_P_PP__ (fld w 22 1) (fld w 16 4) (fld w 10 4) (fld w 5 4) (fld w 4 1) (fld w 0
        4)),
    (decode_BRKN_P_P_PP__ (fld w 22 1) (fld w 10 4) (fld w 5 4) (fld w 0 4)),
    (decode_BRKNS_P_P_PP__ (fld w 22 1) (fld w 10 4) (fld w 5 4) (fld w 0 4)),
    (decode_INSR_Z_V__ (fld w 22 2) (fld w 5 5) (fld w 0 5)),
    (decode_INSR_Z_R__ (fld w 22 2) (fld w 5 5) (fld w 0 5)),
    (decode_SDOT_Z_ZZZ__ (fld w 22 2) (fld w 16 5) (fld w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_SDOT_Z_ZZZi_S (fld w 22 2) (fld w 19 2) (fld w 16 3) (fld w 10 1) (fld w 5 5) (fld w 0
        5)),
    (decode_SDOT_Z_ZZZi_D (fld w 22 2) (fld w 20 1) (fld w 16 4) (fld w 10 1) (fld w 5 5) (fld w 0
        5)),
    (decode_UDOT_Z_ZZZ__ (fld w 22 2) (fld w 16 5) (fld w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_UDOT_Z_ZZZi_S (fld w 22 2) (fld w 19 2) (fld w 16 3) (fld w 10 1) (fld w 5 5) (fld w 0
        5)),
    (decode_UDOT_Z_ZZZi_D (fld w 22 2) (fld w 20 1) (fld w 16 4) (fld w 10 1) (fld w 5 5) (fld w 0
        5)),
    (decode_USDOT_Z_ZZZ_S (fld w 22 2) (fld w 16 5) (fld w 5 5) (fld w 0 5)),
    (decode_USDOT_Z_ZZZi_S (fld w 22 2) (fld w 19 2) (fld w 16 3) (fld w 10 1) (fld w 5 5) (fld w 0
        5)),
    (decode_SUDOT_Z_ZZZi_S (fld w 22 2) (fld w 19 2) (fld w 16 3) (fld w 10 1) (fld w 5 5) (fld w 0
        5)),
    (decode_SDOT_Z32_ZZZ__ (fld w 16 5) (fld w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_SDOT_Z32_ZZZi__ (fld w 19 2) (fld w 16 3) (fld w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_UDOT_Z32_ZZZ__ (fld w 16 5) (fld w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_UDOT_Z32_ZZZi__ (fld w 19 2) (fld w 16 3) (fld w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_SQABS_Z_P_Z__ (fld w 22 2) (fld w 19 1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_SQNEG_Z_P_Z__ (fld w 22 2) (fld w 19 1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_SQDMULH_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_SQRDMULH_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_SQRDMLAH_Z_ZZZ__ (fld w 22 2) (fld w 16 5) (fld w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_SQRDMLSH_Z_ZZZ__ (fld w 22 2) (fld w 16 5) (fld w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_ADDP_Z_P_ZZ__ (fld w 22 2) (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_UMAXP_Z_P_ZZ__ (fld w 22 2) (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_SMAXP_Z_P_ZZ__ (fld w 22 2) (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_UMINP_Z_P_ZZ__ (fld w 22 2) (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_SMINP_Z_P_ZZ__ (fld w 22 2) (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_SADALP_Z_P_Z__ (fld w 22 2) (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_UADALP_Z_P_Z__ (fld w 22 2) (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_SHRNB_Z_ZI__ (fld w 22 1) (fld w 19 2) (fld w 16 3) (fld w 12 1) (fld w 11 1) (fld w 10
        1) (fld w 5 5) (fld w 0 5)),
    (decode_SHRNT_Z_ZI__ (fld w 22 1) (fld w 19 2) (fld w 16 3) (fld w 12 1) (fld w 11 1) (fld w 10
        1) (fld w 5 5) (fld w 0 5))
  ]

noncomputable def entries (pc : Int) (word : BitVec 32) : List Arm :=
  routes.zipWith (fun r a => ⟨r, a⟩) (actions pc word)

theorem entries_routes (pc : Int) (word : BitVec 32) :
    (entries pc word).map Arm.route = routes := by
  rfl

theorem exactSegment (pc : Int) (word : BitVec 32) :
    __DecodeA64_SVE__seg11 pc word = runSegment word (entries pc word) := by
  unfold __DecodeA64_SVE__seg11 entries routes actions
  simp (config := {decide := true}) only [List.zipWith, runSegment, fld, Guard.test,
    Sail.BitVec.extractLsb, BitVec.extractLsb, Sail.BitVec.castWidth_eq, Nat.reduceSub,
        Nat.reduceAdd,
    singletonSlice, BitVec.extractLsb'_eq_self, Bool.and_assoc, Bool.or_assoc] <;> rfl

end IsaWitness.ModelIface.Decode.Groups.SVE.S11
