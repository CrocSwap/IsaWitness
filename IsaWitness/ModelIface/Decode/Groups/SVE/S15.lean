/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.SimdRouting

@[expose] public section

/-! Scratch probe: SVE segment 15 as a route table (D776). -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode.SimdRouting
set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.Groups.SVE.S15

def routes : List Route :=
  [
    ⟨.both (.slice 21 11 551#11) (.slice 12 4 6#4), 1659⟩,
    ⟨.both (.slice 24 8 68#8) (.both (.slice 21 1 0#1) (.slice 12 4 3#4)), 1660⟩,
    ⟨.both (.slice 21 11 549#11) (.slice 12 4 7#4), 1661⟩,
    ⟨.both (.slice 21 11 551#11) (.slice 12 4 7#4), 1662⟩,
    ⟨.both (.slice 24 8 4#8) (.both (.slice 21 1 1#1) (.slice 10 6 24#6)), 1663⟩,
    ⟨.both (.slice 23 9 136#9) (.both (.slice 21 1 1#1) (.slice 10 6 62#6)), 1664⟩,
    ⟨.both (.slice 21 11 549#11) (.slice 10 6 62#6), 1665⟩,
    ⟨.both (.slice 21 11 551#11) (.slice 10 6 62#6), 1666⟩,
    ⟨.both (.slice 23 9 136#9) (.both (.slice 21 1 1#1) (.slice 10 6 2#6)), 1667⟩,
    ⟨.both (.slice 21 11 549#11) (.slice 10 6 2#6), 1668⟩,
    ⟨.both (.slice 21 11 551#11) (.slice 10 6 2#6), 1669⟩,
    ⟨.both (.slice 23 9 136#9) (.both (.slice 21 1 1#1) (.slice 10 6 3#6)), 1670⟩,
    ⟨.both (.slice 21 11 549#11) (.slice 10 6 3#6), 1671⟩,
    ⟨.both (.slice 21 11 551#11) (.slice 10 6 3#6), 1672⟩,
    ⟨.both (.slice 21 11 549#11) (.both (.slice 12 4 12#4) (.slice 10 1 0#1)), 1673⟩,
    ⟨.both (.slice 21 11 551#11) (.both (.slice 12 4 12#4) (.slice 10 1 0#1)), 1674⟩,
    ⟨.both (.slice 21 11 549#11) (.both (.slice 12 4 12#4) (.slice 10 1 1#1)), 1675⟩,
    ⟨.both (.slice 21 11 551#11) (.both (.slice 12 4 12#4) (.slice 10 1 1#1)), 1676⟩,
    ⟨.both (.slice 21 11 549#11) (.both (.slice 12 4 13#4) (.slice 10 1 0#1)), 1677⟩,
    ⟨.both (.slice 21 11 551#11) (.both (.slice 12 4 13#4) (.slice 10 1 0#1)), 1678⟩,
    ⟨.both (.slice 21 11 549#11) (.both (.slice 12 4 13#4) (.slice 10 1 1#1)), 1679⟩,
    ⟨.both (.slice 21 11 551#11) (.both (.slice 12 4 13#4) (.slice 10 1 1#1)), 1680⟩,
    ⟨.both (.slice 21 11 549#11) (.both (.slice 12 4 8#4) (.slice 10 1 0#1)), 1681⟩,
    ⟨.both (.slice 21 11 551#11) (.both (.slice 12 4 8#4) (.slice 10 1 0#1)), 1682⟩,
    ⟨.both (.slice 21 11 549#11) (.both (.slice 12 4 8#4) (.slice 10 1 1#1)), 1683⟩,
    ⟨.both (.slice 21 11 551#11) (.both (.slice 12 4 8#4) (.slice 10 1 1#1)), 1684⟩,
    ⟨.both (.slice 21 11 549#11) (.both (.slice 12 4 9#4) (.slice 10 1 0#1)), 1685⟩,
    ⟨.both (.slice 21 11 551#11) (.both (.slice 12 4 9#4) (.slice 10 1 0#1)), 1686⟩,
    ⟨.both (.slice 21 11 549#11) (.both (.slice 12 4 9#4) (.slice 10 1 1#1)), 1687⟩,
    ⟨.both (.slice 21 11 551#11) (.both (.slice 12 4 9#4) (.slice 10 1 1#1)), 1688⟩,
    ⟨.both (.slice 21 11 549#11) (.both (.slice 12 4 10#4) (.slice 10 1 0#1)), 1689⟩,
    ⟨.both (.slice 21 11 551#11) (.both (.slice 12 4 10#4) (.slice 10 1 0#1)), 1690⟩,
    ⟨.both (.slice 21 11 549#11) (.both (.slice 12 4 10#4) (.slice 10 1 1#1)), 1691⟩,
    ⟨.both (.slice 21 11 551#11) (.both (.slice 12 4 10#4) (.slice 10 1 1#1)), 1692⟩
  ]

noncomputable def actions (pc : Int) (w : BitVec 32) : List (SailM Unit) :=
  [
    (decode_CMLA_Z_ZZZi_S (fld w 22 2) (fld w 20 1) (fld w 16 4) (fld w 10 2) (fld w 5 5) (fld w 0
        5)),
    (decode_SQRDCMLAH_Z_ZZZ__ (fld w 22 2) (fld w 16 5) (fld w 10 2) (fld w 5 5) (fld w 0 5)),
    (decode_SQRDCMLAH_Z_ZZZi_H (fld w 22 2) (fld w 19 2) (fld w 16 3) (fld w 10 2) (fld w 5 5) (fld
        w 0 5)),
    (decode_SQRDCMLAH_Z_ZZZi_S (fld w 22 2) (fld w 20 1) (fld w 16 4) (fld w 10 2) (fld w 5 5) (fld
        w 0 5)),
    (decode_MUL_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 5 5) (fld w 0 5)),
    (decode_MUL_Z_ZZi_H (fld w 22 1) (fld w 19 2) (fld w 16 3) (fld w 5 5) (fld w 0 5)),
    (decode_MUL_Z_ZZi_S (fld w 22 2) (fld w 19 2) (fld w 16 3) (fld w 5 5) (fld w 0 5)),
    (decode_MUL_Z_ZZi_D (fld w 22 2) (fld w 20 1) (fld w 16 4) (fld w 5 5) (fld w 0 5)),
    (decode_MLA_Z_ZZZi_H (fld w 22 1) (fld w 19 2) (fld w 16 3) (fld w 10 1) (fld w 5 5) (fld w 0
        5)),
    (decode_MLA_Z_ZZZi_S (fld w 22 2) (fld w 19 2) (fld w 16 3) (fld w 10 1) (fld w 5 5) (fld w 0
        5)),
    (decode_MLA_Z_ZZZi_D (fld w 22 2) (fld w 20 1) (fld w 16 4) (fld w 10 1) (fld w 5 5) (fld w 0
        5)),
    (decode_MLS_Z_ZZZi_H (fld w 22 1) (fld w 19 2) (fld w 16 3) (fld w 10 1) (fld w 5 5) (fld w 0
        5)),
    (decode_MLS_Z_ZZZi_S (fld w 22 2) (fld w 19 2) (fld w 16 3) (fld w 10 1) (fld w 5 5) (fld w 0
        5)),
    (decode_MLS_Z_ZZZi_D (fld w 22 2) (fld w 20 1) (fld w 16 4) (fld w 10 1) (fld w 5 5) (fld w 0
        5)),
    (decode_SMULLB_Z_ZZi_S (fld w 22 2) (fld w 19 2) (fld w 16 3) (fld w 12 1) (fld w 11 1) (fld w
        10 1) (fld w 5 5) (fld w 0 5)),
    (decode_SMULLB_Z_ZZi_D (fld w 22 2) (fld w 20 1) (fld w 16 4) (fld w 12 1) (fld w 11 1) (fld w
        10 1) (fld w 5 5) (fld w 0 5)),
    (decode_SMULLT_Z_ZZi_S (fld w 22 2) (fld w 19 2) (fld w 16 3) (fld w 12 1) (fld w 11 1) (fld w
        10 1) (fld w 5 5) (fld w 0 5)),
    (decode_SMULLT_Z_ZZi_D (fld w 22 2) (fld w 20 1) (fld w 16 4) (fld w 12 1) (fld w 11 1) (fld w
        10 1) (fld w 5 5) (fld w 0 5)),
    (decode_UMULLB_Z_ZZi_S (fld w 22 2) (fld w 19 2) (fld w 16 3) (fld w 12 1) (fld w 11 1) (fld w
        10 1) (fld w 5 5) (fld w 0 5)),
    (decode_UMULLB_Z_ZZi_D (fld w 22 2) (fld w 20 1) (fld w 16 4) (fld w 12 1) (fld w 11 1) (fld w
        10 1) (fld w 5 5) (fld w 0 5)),
    (decode_UMULLT_Z_ZZi_S (fld w 22 2) (fld w 19 2) (fld w 16 3) (fld w 12 1) (fld w 11 1) (fld w
        10 1) (fld w 5 5) (fld w 0 5)),
    (decode_UMULLT_Z_ZZi_D (fld w 22 2) (fld w 20 1) (fld w 16 4) (fld w 12 1) (fld w 11 1) (fld w
        10 1) (fld w 5 5) (fld w 0 5)),
    (decode_SMLALB_Z_ZZZi_S (fld w 22 2) (fld w 19 2) (fld w 16 3) (fld w 13 1) (fld w 12 1) (fld w
        11 1) (fld w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_SMLALB_Z_ZZZi_D (fld w 22 2) (fld w 20 1) (fld w 16 4) (fld w 13 1) (fld w 12 1) (fld w
        11 1) (fld w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_SMLALT_Z_ZZZi_S (fld w 22 2) (fld w 19 2) (fld w 16 3) (fld w 13 1) (fld w 12 1) (fld w
        11 1) (fld w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_SMLALT_Z_ZZZi_D (fld w 22 2) (fld w 20 1) (fld w 16 4) (fld w 13 1) (fld w 12 1) (fld w
        11 1) (fld w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_UMLALB_Z_ZZZi_S (fld w 22 2) (fld w 19 2) (fld w 16 3) (fld w 13 1) (fld w 12 1) (fld w
        11 1) (fld w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_UMLALB_Z_ZZZi_D (fld w 22 2) (fld w 20 1) (fld w 16 4) (fld w 13 1) (fld w 12 1) (fld w
        11 1) (fld w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_UMLALT_Z_ZZZi_S (fld w 22 2) (fld w 19 2) (fld w 16 3) (fld w 13 1) (fld w 12 1) (fld w
        11 1) (fld w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_UMLALT_Z_ZZZi_D (fld w 22 2) (fld w 20 1) (fld w 16 4) (fld w 13 1) (fld w 12 1) (fld w
        11 1) (fld w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_SMLSLB_Z_ZZZi_S (fld w 22 2) (fld w 19 2) (fld w 16 3) (fld w 13 1) (fld w 12 1) (fld w
        11 1) (fld w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_SMLSLB_Z_ZZZi_D (fld w 22 2) (fld w 20 1) (fld w 16 4) (fld w 13 1) (fld w 12 1) (fld w
        11 1) (fld w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_SMLSLT_Z_ZZZi_S (fld w 22 2) (fld w 19 2) (fld w 16 3) (fld w 13 1) (fld w 12 1) (fld w
        11 1) (fld w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_SMLSLT_Z_ZZZi_D (fld w 22 2) (fld w 20 1) (fld w 16 4) (fld w 13 1) (fld w 12 1) (fld w
        11 1) (fld w 10 1) (fld w 5 5) (fld w 0 5))
  ]

noncomputable def entries (pc : Int) (word : BitVec 32) : List Arm :=
  routes.zipWith (fun r a => ⟨r, a⟩) (actions pc word)

theorem entries_routes (pc : Int) (word : BitVec 32) :
    (entries pc word).map Arm.route = routes := by
  rfl

theorem exactSegment (pc : Int) (word : BitVec 32) :
    __DecodeA64_SVE__seg15 pc word = runSegment word (entries pc word) := by
  unfold __DecodeA64_SVE__seg15 entries routes actions
  simp (config := {decide := true}) only [List.zipWith, runSegment, fld, Guard.test,
    Sail.BitVec.extractLsb, BitVec.extractLsb, Sail.BitVec.castWidth_eq, Nat.reduceSub,
        Nat.reduceAdd,
    singletonSlice, BitVec.extractLsb'_eq_self, Bool.and_assoc, Bool.or_assoc] <;> rfl

end IsaWitness.ModelIface.Decode.Groups.SVE.S15
