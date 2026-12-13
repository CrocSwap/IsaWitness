/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.SimdRouting

@[expose] public section

/-! Scratch probe: SVE segment 16 as a route table (D776). -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode.SimdRouting
set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.Groups.SVE.S16

def routes : List Route :=
  [
    ⟨.both (.slice 21 11 549#11) (.both (.slice 12 4 11#4) (.slice 10 1 0#1)), 1693⟩,
    ⟨.both (.slice 21 11 551#11) (.both (.slice 12 4 11#4) (.slice 10 1 0#1)), 1694⟩,
    ⟨.both (.slice 21 11 549#11) (.both (.slice 12 4 11#4) (.slice 10 1 1#1)), 1695⟩,
    ⟨.both (.slice 21 11 551#11) (.both (.slice 12 4 11#4) (.slice 10 1 1#1)), 1696⟩,
    ⟨.both (.slice 21 11 549#11) (.both (.slice 12 4 14#4) (.slice 10 1 0#1)), 1697⟩,
    ⟨.both (.slice 21 11 551#11) (.both (.slice 12 4 14#4) (.slice 10 1 0#1)), 1698⟩,
    ⟨.both (.slice 21 11 549#11) (.both (.slice 12 4 14#4) (.slice 10 1 1#1)), 1699⟩,
    ⟨.both (.slice 21 11 551#11) (.both (.slice 12 4 14#4) (.slice 10 1 1#1)), 1700⟩,
    ⟨.both (.slice 21 11 549#11) (.both (.slice 12 4 2#4) (.slice 10 1 0#1)), 1701⟩,
    ⟨.both (.slice 21 11 551#11) (.both (.slice 12 4 2#4) (.slice 10 1 0#1)), 1702⟩,
    ⟨.both (.slice 21 11 549#11) (.both (.slice 12 4 2#4) (.slice 10 1 1#1)), 1703⟩,
    ⟨.both (.slice 21 11 551#11) (.both (.slice 12 4 2#4) (.slice 10 1 1#1)), 1704⟩,
    ⟨.both (.slice 21 11 549#11) (.both (.slice 12 4 3#4) (.slice 10 1 0#1)), 1705⟩,
    ⟨.both (.slice 21 11 551#11) (.both (.slice 12 4 3#4) (.slice 10 1 0#1)), 1706⟩,
    ⟨.both (.slice 21 11 549#11) (.both (.slice 12 4 3#4) (.slice 10 1 1#1)), 1707⟩,
    ⟨.both (.slice 21 11 551#11) (.both (.slice 12 4 3#4) (.slice 10 1 1#1)), 1708⟩,
    ⟨.both (.slice 24 8 68#8) (.both (.slice 21 1 0#1) (.slice 10 6 2#6)), 1709⟩,
    ⟨.both (.slice 24 8 68#8) (.both (.slice 21 1 0#1) (.slice 10 6 3#6)), 1710⟩,
    ⟨.both (.slice 23 9 136#9) (.both (.slice 21 1 1#1) (.slice 10 6 61#6)), 1711⟩,
    ⟨.both (.slice 21 11 549#11) (.slice 10 6 61#6), 1712⟩,
    ⟨.both (.slice 21 11 551#11) (.slice 10 6 61#6), 1713⟩,
    ⟨.both (.slice 23 9 136#9) (.both (.slice 21 1 1#1) (.slice 10 6 4#6)), 1714⟩,
    ⟨.both (.slice 21 11 549#11) (.slice 10 6 4#6), 1715⟩,
    ⟨.both (.slice 21 11 551#11) (.slice 10 6 4#6), 1716⟩,
    ⟨.both (.slice 23 9 136#9) (.both (.slice 21 1 1#1) (.slice 10 6 5#6)), 1717⟩,
    ⟨.both (.slice 21 11 549#11) (.slice 10 6 5#6), 1718⟩,
    ⟨.both (.slice 21 11 551#11) (.slice 10 6 5#6), 1719⟩,
    ⟨.both (.slice 24 8 68#8) (.slice 13 9 132#9), 1720⟩,
    ⟨.both (.slice 24 8 68#8) (.slice 13 9 148#9), 1721⟩,
    ⟨.both (.slice 24 8 68#8) (.slice 13 9 180#9), 1722⟩,
    ⟨.both (.slice 24 8 68#8) (.slice 13 9 164#9), 1723⟩,
    ⟨.both (.slice 24 8 68#8) (.slice 13 9 140#9), 1724⟩,
    ⟨.both (.slice 24 8 68#8) (.slice 13 9 156#9), 1725⟩,
    ⟨.both (.slice 24 8 68#8) (.slice 13 9 188#9), 1726⟩,
    ⟨.both (.slice 24 8 68#8) (.slice 13 9 172#9), 1727⟩
  ]

noncomputable def actions (pc : Int) (w : BitVec 32) : List (SailM Unit) :=
  [
    (decode_UMLSLB_Z_ZZZi_S (fld w 22 2) (fld w 19 2) (fld w 16 3) (fld w 13 1) (fld w 12 1) (fld w
        11 1) (fld w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_UMLSLB_Z_ZZZi_D (fld w 22 2) (fld w 20 1) (fld w 16 4) (fld w 13 1) (fld w 12 1) (fld w
        11 1) (fld w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_UMLSLT_Z_ZZZi_S (fld w 22 2) (fld w 19 2) (fld w 16 3) (fld w 13 1) (fld w 12 1) (fld w
        11 1) (fld w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_UMLSLT_Z_ZZZi_D (fld w 22 2) (fld w 20 1) (fld w 16 4) (fld w 13 1) (fld w 12 1) (fld w
        11 1) (fld w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_SQDMULLB_Z_ZZi_S (fld w 22 2) (fld w 19 2) (fld w 16 3) (fld w 11 1) (fld w 10 1) (fld w
        5 5) (fld w 0 5)),
    (decode_SQDMULLB_Z_ZZi_D (fld w 22 2) (fld w 20 1) (fld w 16 4) (fld w 11 1) (fld w 10 1) (fld w
        5 5) (fld w 0 5)),
    (decode_SQDMULLT_Z_ZZi_S (fld w 22 2) (fld w 19 2) (fld w 16 3) (fld w 11 1) (fld w 10 1) (fld w
        5 5) (fld w 0 5)),
    (decode_SQDMULLT_Z_ZZi_D (fld w 22 2) (fld w 20 1) (fld w 16 4) (fld w 11 1) (fld w 10 1) (fld w
        5 5) (fld w 0 5)),
    (decode_SQDMLALB_Z_ZZZi_S (fld w 22 2) (fld w 19 2) (fld w 16 3) (fld w 12 1) (fld w 11 1) (fld
        w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_SQDMLALB_Z_ZZZi_D (fld w 22 2) (fld w 20 1) (fld w 16 4) (fld w 12 1) (fld w 11 1) (fld
        w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_SQDMLALT_Z_ZZZi_S (fld w 22 2) (fld w 19 2) (fld w 16 3) (fld w 12 1) (fld w 11 1) (fld
        w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_SQDMLALT_Z_ZZZi_D (fld w 22 2) (fld w 20 1) (fld w 16 4) (fld w 12 1) (fld w 11 1) (fld
        w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_SQDMLSLB_Z_ZZZi_S (fld w 22 2) (fld w 19 2) (fld w 16 3) (fld w 12 1) (fld w 11 1) (fld
        w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_SQDMLSLB_Z_ZZZi_D (fld w 22 2) (fld w 20 1) (fld w 16 4) (fld w 12 1) (fld w 11 1) (fld
        w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_SQDMLSLT_Z_ZZZi_S (fld w 22 2) (fld w 19 2) (fld w 16 3) (fld w 12 1) (fld w 11 1) (fld
        w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_SQDMLSLT_Z_ZZZi_D (fld w 22 2) (fld w 20 1) (fld w 16 4) (fld w 12 1) (fld w 11 1) (fld
        w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_SQDMLALBT_Z_ZZZ__ (fld w 22 2) (fld w 16 5) (fld w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_SQDMLSLBT_Z_ZZZ__ (fld w 22 2) (fld w 16 5) (fld w 10 1) (fld w 5 5) (fld w 0 5)),
    (decode_SQRDMULH_Z_ZZi_H (fld w 22 1) (fld w 19 2) (fld w 16 3) (fld w 10 1) (fld w 5 5) (fld w
        0 5)),
    (decode_SQRDMULH_Z_ZZi_S (fld w 22 2) (fld w 19 2) (fld w 16 3) (fld w 10 1) (fld w 5 5) (fld w
        0 5)),
    (decode_SQRDMULH_Z_ZZi_D (fld w 22 2) (fld w 20 1) (fld w 16 4) (fld w 10 1) (fld w 5 5) (fld w
        0 5)),
    (decode_SQRDMLAH_Z_ZZZi_H (fld w 22 1) (fld w 19 2) (fld w 16 3) (fld w 10 1) (fld w 5 5) (fld w
        0 5)),
    (decode_SQRDMLAH_Z_ZZZi_S (fld w 22 2) (fld w 19 2) (fld w 16 3) (fld w 10 1) (fld w 5 5) (fld w
        0 5)),
    (decode_SQRDMLAH_Z_ZZZi_D (fld w 22 2) (fld w 20 1) (fld w 16 4) (fld w 10 1) (fld w 5 5) (fld w
        0 5)),
    (decode_SQRDMLSH_Z_ZZZi_H (fld w 22 1) (fld w 19 2) (fld w 16 3) (fld w 10 1) (fld w 5 5) (fld w
        0 5)),
    (decode_SQRDMLSH_Z_ZZZi_S (fld w 22 2) (fld w 19 2) (fld w 16 3) (fld w 10 1) (fld w 5 5) (fld w
        0 5)),
    (decode_SQRDMLSH_Z_ZZZi_D (fld w 22 2) (fld w 20 1) (fld w 16 4) (fld w 10 1) (fld w 5 5) (fld w
        0 5)),
    (decode_SHADD_Z_P_ZZ__ (fld w 22 2) (fld w 18 1) (fld w 17 1) (fld w 16 1) (fld w 10 3) (fld w 5
        5) (fld w 0 5)),
    (decode_SHSUB_Z_P_ZZ__ (fld w 22 2) (fld w 18 1) (fld w 17 1) (fld w 16 1) (fld w 10 3) (fld w 5
        5) (fld w 0 5)),
    (decode_SHSUBR_Z_P_ZZ__ (fld w 22 2) (fld w 18 1) (fld w 17 1) (fld w 16 1) (fld w 10 3) (fld w
        5 5) (fld w 0 5)),
    (decode_SRHADD_Z_P_ZZ__ (fld w 22 2) (fld w 18 1) (fld w 17 1) (fld w 16 1) (fld w 10 3) (fld w
        5 5) (fld w 0 5)),
    (decode_UHADD_Z_P_ZZ__ (fld w 22 2) (fld w 18 1) (fld w 17 1) (fld w 16 1) (fld w 10 3) (fld w 5
        5) (fld w 0 5)),
    (decode_UHSUB_Z_P_ZZ__ (fld w 22 2) (fld w 18 1) (fld w 17 1) (fld w 16 1) (fld w 10 3) (fld w 5
        5) (fld w 0 5)),
    (decode_UHSUBR_Z_P_ZZ__ (fld w 22 2) (fld w 18 1) (fld w 17 1) (fld w 16 1) (fld w 10 3) (fld w
        5 5) (fld w 0 5)),
    (decode_URHADD_Z_P_ZZ__ (fld w 22 2) (fld w 18 1) (fld w 17 1) (fld w 16 1) (fld w 10 3) (fld w
        5 5) (fld w 0 5))
  ]

noncomputable def entries (pc : Int) (word : BitVec 32) : List Arm :=
  routes.zipWith (fun r a => ⟨r, a⟩) (actions pc word)

theorem entries_routes (pc : Int) (word : BitVec 32) :
    (entries pc word).map Arm.route = routes := by
  rfl

theorem exactSegment (pc : Int) (word : BitVec 32) :
    __DecodeA64_SVE__seg16 pc word = runSegment word (entries pc word) := by
  unfold __DecodeA64_SVE__seg16 entries routes actions
  simp (config := {decide := true}) only [List.zipWith, runSegment, fld, Guard.test,
    Sail.BitVec.extractLsb, BitVec.extractLsb, Sail.BitVec.castWidth_eq, Nat.reduceSub,
        Nat.reduceAdd,
    singletonSlice, BitVec.extractLsb'_eq_self, Bool.and_assoc, Bool.or_assoc] <;> rfl

end IsaWitness.ModelIface.Decode.Groups.SVE.S16
