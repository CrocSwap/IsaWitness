/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.SimdRouting

@[expose] public section

/-! Scratch probe: SVE segment 17 as a route table (D776). -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode.SimdRouting
set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.Groups.SVE.S17

def routes : List Route :=
  [
    ⟨.both (.slice 24 8 68#8) (.slice 13 9 196#9), 1728⟩,
    ⟨.both (.slice 24 8 68#8) (.slice 13 9 204#9), 1729⟩,
    ⟨.both (.slice 24 8 68#8) (.slice 13 9 212#9), 1730⟩,
    ⟨.both (.slice 24 8 68#8) (.slice 13 9 220#9), 1731⟩,
    ⟨.both (.slice 24 8 68#8) (.slice 13 9 244#9), 1732⟩,
    ⟨.both (.slice 24 8 68#8) (.slice 13 9 252#9), 1733⟩,
    ⟨.both (.slice 24 8 68#8) (.slice 13 9 228#9), 1734⟩,
    ⟨.both (.slice 24 8 68#8) (.slice 13 9 236#9), 1735⟩,
    ⟨.both (.slice 24 8 69#8) (.both (.slice 21 1 0#1) (.slice 10 6 61#6)), 1736⟩,
    ⟨.both (.slice 24 8 69#8) (.both (.slice 21 1 0#1) (.slice 10 6 60#6)), 1737⟩,
    ⟨.both (.slice 24 8 5#8) (.both (.slice 21 1 1#1) (.slice 10 6 11#6)), 1738⟩,
    ⟨.both (.slice 24 8 68#8) (.slice 13 9 5#9), 1739⟩,
    ⟨.both (.slice 24 8 68#8) (.slice 13 9 13#9), 1740⟩,
    ⟨.both (.slice 24 8 69#8) (.both (.slice 21 1 1#1) (.both (.slice 13 3 4#3) (.slice 4 1
        0#1))), 1741⟩,
    ⟨.both (.slice 24 8 69#8) (.both (.slice 21 1 1#1) (.both (.slice 13 3 4#3) (.slice 4 1
        1#1))), 1742⟩,
    ⟨.both (.slice 24 8 69#8) (.both (.slice 21 1 1#1) (.slice 13 3 6#3)), 1743⟩,
    ⟨.both (.slice 24 8 69#8) (.both (.slice 21 1 1#1) (.slice 10 6 40#6)), 1744⟩,
    ⟨.both (.slice 24 8 37#8) (.both (.slice 21 1 1#1) (.both (.slice 10 6 12#6) (.slice 4 1
        0#1))), 1745⟩,
    ⟨.both (.slice 24 8 37#8) (.both (.slice 21 1 1#1) (.both (.slice 10 6 12#6) (.slice 4 1
        1#1))), 1746⟩,
    ⟨.both (.slice 24 8 69#8) (.both (.slice 21 1 0#1) (.slice 10 6 45#6)), 1747⟩,
    ⟨.both (.slice 24 8 69#8) (.both (.slice 21 1 0#1) (.slice 10 6 44#6)), 1748⟩,
    ⟨.both (.slice 24 8 69#8) (.both (.slice 21 1 0#1) (.slice 10 6 46#6)), 1749⟩,
    ⟨.both (.slice 24 8 69#8) (.both (.slice 21 1 0#1) (.slice 10 6 36#6)), 1750⟩,
    ⟨.both (.slice 24 8 69#8) (.both (.slice 21 1 0#1) (.slice 10 6 37#6)), 1751⟩,
    ⟨.both (.slice 24 8 68#8) (.both (.slice 21 1 0#1) (.slice 12 4 1#4)), 1752⟩,
    ⟨.both (.slice 21 11 549#11) (.slice 12 4 4#4), 1753⟩,
    ⟨.both (.slice 21 11 551#11) (.slice 12 4 4#4), 1754⟩,
    ⟨.both (.slice 21 11 552#11) (.slice 10 6 38#6), 1755⟩,
    ⟨.both (.slice 21 11 558#11) (.slice 10 6 38#6), 1756⟩,
    ⟨.both (.slice 21 11 556#11) (.slice 10 6 38#6), 1757⟩,
    ⟨.both (.slice 23 9 136#9) (.both (.slice 21 1 1#1) (.slice 10 6 60#6)), 1758⟩,
    ⟨.both (.slice 21 11 549#11) (.slice 10 6 60#6), 1759⟩,
    ⟨.both (.slice 21 11 551#11) (.slice 10 6 60#6), 1760⟩,
    ⟨.both (.slice 24 8 69#8) (.both (.slice 21 1 0#1) (.slice 10 6 58#6)), 1761⟩,
    ⟨.both (.slice 24 8 69#8) (.both (.slice 21 1 0#1) (.slice 10 6 56#6)), 1762⟩,
    ⟨.both (.slice 24 8 69#8) (.both (.slice 21 1 0#1) (.slice 10 6 59#6)), 1763⟩,
    ⟨.both (.slice 24 8 69#8) (.both (.slice 21 1 0#1) (.slice 10 6 57#6)), 1764⟩,
    ⟨.slice 10 22 1132729#22, 1765⟩,
    ⟨.slice 10 22 1132728#22, 1766⟩,
    ⟨.slice 5 27 36243232#27, 1767⟩,
    ⟨.slice 5 27 36243200#27, 1768⟩,
    ⟨.both (.slice 21 11 553#11) (.slice 10 6 61#6), 1769⟩
  ]

noncomputable def actions {real : Type} [Sail.SailReal real] (pc : Int) (w : BitVec
    32) : List (SailM Unit) :=
  [
    (decode_SQADD_Z_P_ZZ__ (fld w 22 2) (fld w 17 1) (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0
        5)),
    (decode_UQADD_Z_P_ZZ__ (fld w 22 2) (fld w 17 1) (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0
        5)),
    (decode_SQSUB_Z_P_ZZ__ (fld w 22 2) (fld w 17 1) (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0
        5)),
    (decode_UQSUB_Z_P_ZZ__ (fld w 22 2) (fld w 17 1) (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0
        5)),
    (decode_SQSUBR_Z_P_ZZ__ (fld w 22 2) (fld w 17 1) (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0
        5)),
    (decode_UQSUBR_Z_P_ZZ__ (fld w 22 2) (fld w 17 1) (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0
        5)),
    (decode_SUQADD_Z_P_ZZ__ (fld w 22 2) (fld w 17 1) (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0
        5)),
    (decode_USQADD_Z_P_ZZ__ (fld w 22 2) (fld w 17 1) (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0
        5)),
    (decode_SLI_Z_ZZI__ (fld w 22 2) (fld w 19 2) (fld w 16 3) (fld w 5 5) (fld w 0 5)),
    (decode_SRI_Z_ZZI__ (fld w 22 2) (fld w 19 2) (fld w 16 3) (fld w 5 5) (fld w 0 5)),
    (decode_TBX_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 5 5) (fld w 0 5)),
    (decode_URECPE_Z_P_Z__ (fld w 22 2) (fld w 19 1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_URSQRTE_Z_P_Z__ (fld w 22 2) (fld w 19 1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_MATCH_P_P_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 4)),
    (decode_NMATCH_P_P_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 4)),
    (decode_HISTCNT_Z_P_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_HISTSEG_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 5 5) (fld w 0 5)),
    (decode_WHILEWR_P_RR__ (fld w 22 2) (fld w 16 5) (fld w 5 5) (fld w 4 1) (fld w 0 4)),
    (decode_WHILERW_P_RR__ (fld w 22 2) (fld w 16 5) (fld w 5 5) (fld w 4 1) (fld w 0 4)),
    (decode_BDEP_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 5 5) (fld w 0 5)),
    (decode_BEXT_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 5 5) (fld w 0 5)),
    (decode_BGRP_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 5 5) (fld w 0 5)),
    (decode_EORBT_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_EORTB_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_CDOT_Z_ZZZ__ (fld w 22 2) (fld w 16 5) (fld w 10 2) (fld w 5 5) (fld w 0 5)),
    (decode_CDOT_Z_ZZZi_S (fld w 22 2) (fld w 19 2) (fld w 16 3) (fld w 10 2) (fld w 5 5) (fld w 0
        5)),
    (decode_CDOT_Z_ZZZi_D (fld w 22 2) (fld w 20 1) (fld w 16 4) (fld w 10 2) (fld w 5 5) (fld w 0
        5)),
    (decode_SMMLA_Z_ZZZ__ (fld w 22 2) (fld w 16 5) (fld w 5 5) (fld w 0 5)),
    (decode_UMMLA_Z_ZZZ__ (fld w 22 2) (fld w 16 5) (fld w 5 5) (fld w 0 5)),
    (decode_USMMLA_Z_ZZZ__ (fld w 22 2) (fld w 16 5) (fld w 5 5) (fld w 0 5)),
    (decode_SQDMULH_Z_ZZi_H (fld w 22 1) (fld w 19 2) (fld w 16 3) (fld w 10 1) (fld w 5 5) (fld w 0
        5)),
    (decode_SQDMULH_Z_ZZi_S (fld w 22 2) (fld w 19 2) (fld w 16 3) (fld w 10 1) (fld w 5 5) (fld w 0
        5)),
    (decode_SQDMULH_Z_ZZi_D (fld w 22 2) (fld w 20 1) (fld w 16 4) (fld w 10 1) (fld w 5 5) (fld w 0
        5)),
    (decode_SRSRA_Z_ZI__ (fld w 22 2) (fld w 19 2) (fld w 16 3) (fld w 11 1) (fld w 10 1) (fld w 5
        5) (fld w 0 5)),
    (decode_SSRA_Z_ZI__ (fld w 22 2) (fld w 19 2) (fld w 16 3) (fld w 11 1) (fld w 10 1) (fld w 5
        5) (fld w 0 5)),
    (decode_URSRA_Z_ZI__ (fld w 22 2) (fld w 19 2) (fld w 16 3) (fld w 11 1) (fld w 10 1) (fld w 5
        5) (fld w 0 5)),
    (decode_USRA_Z_ZI__ (fld w 22 2) (fld w 19 2) (fld w 16 3) (fld w 11 1) (fld w 10 1) (fld w 5
        5) (fld w 0 5)),
    (decode_AESD_Z_ZZ__ (fld w 22 2) (fld w 5 5) (fld w 0 5)),
    (decode_AESE_Z_ZZ__ (fld w 22 2) (fld w 5 5) (fld w 0 5)),
    (decode_AESIMC_Z_Z__ (fld w 22 2) (fld w 0 5)),
    (decode_AESMC_Z_Z__ (fld w 22 2) (fld w 0 5)),
    (decode_RAX1_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 5 5) (fld w 0 5))
  ]

noncomputable def entries {real : Type} [Sail.SailReal real] (pc : Int) (word : BitVec
    32) : List Arm :=
  routes.zipWith (fun r a => ⟨r, a⟩) (actions (real := real) pc word)

theorem entries_routes {real : Type} [Sail.SailReal real] (pc : Int) (word : BitVec 32) :
    (entries (real := real) pc word).map Arm.route = routes := by
  rfl

theorem exactSegment {real : Type} [Sail.SailReal real] (pc : Int) (word : BitVec 32) :
    __DecodeA64_SVE__seg17 (real := real) pc word = runSegment word (entries (real :=
        real) pc word) := by
  unfold __DecodeA64_SVE__seg17 entries routes actions
  simp (config := {decide := true}) only [List.zipWith, runSegment, fld, Guard.test,
    Sail.BitVec.extractLsb, BitVec.extractLsb, Sail.BitVec.castWidth_eq, Nat.reduceSub,
        Nat.reduceAdd,
    singletonSlice, BitVec.extractLsb'_eq_self, Bool.and_assoc, Bool.or_assoc] <;> rfl

end IsaWitness.ModelIface.Decode.Groups.SVE.S17
