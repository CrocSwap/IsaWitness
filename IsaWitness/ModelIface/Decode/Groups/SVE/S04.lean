/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.SimdRouting

@[expose] public section

/-! Scratch probe: SVE segment 4 as a route table (D776). -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode.SimdRouting
set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.Groups.SVE.S04

def routes : List Route :=
  [
    ⟨.both (.slice 24 8 4#8) (.both (.slice 21 1 1#1) (.slice 10 6 0#6)), 1224⟩,
    ⟨.both (.slice 21 11 33#11) (.slice 10 6 12#6), 1225⟩,
    ⟨.both (.slice 21 11 39#11) (.slice 10 6 12#6), 1226⟩,
    ⟨.both (.slice 21 11 37#11) (.slice 10 6 12#6), 1227⟩,
    ⟨.both (.slice 21 11 35#11) (.slice 10 6 12#6), 1228⟩,
    ⟨.both (.slice 24 8 4#8) (.both (.slice 21 1 1#1) (.slice 10 6 1#6)), 1229⟩,
    ⟨.both (.slice 24 8 4#8) (.slice 13 9 0#9), 1230⟩,
    ⟨.both (.slice 24 8 4#8) (.slice 13 9 208#9), 1231⟩,
    ⟨.both (.slice 24 8 4#8) (.slice 13 9 216#9), 1232⟩,
    ⟨.both (.slice 24 8 4#8) (.slice 13 9 200#9), 1233⟩,
    ⟨.both (.slice 24 8 4#8) (.slice 13 9 156#9), 1234⟩,
    ⟨.both (.slice 24 8 4#8) (.slice 13 9 188#9), 1235⟩,
    ⟨.both (.slice 24 8 4#8) (.slice 13 9 128#9), 1236⟩,
    ⟨.both (.slice 24 8 4#8) (.slice 13 9 192#9), 1237⟩,
    ⟨.both (.slice 24 8 4#8) (.slice 13 9 8#9), 1238⟩,
    ⟨.both (.slice 24 8 4#8) (.slice 13 9 24#9), 1239⟩,
    ⟨.both (.slice 24 8 4#8) (.slice 13 9 140#9), 1240⟩,
    ⟨.both (.slice 24 8 4#8) (.slice 13 9 132#9), 1241⟩,
    ⟨.both (.slice 24 8 4#8) (.slice 13 9 172#9), 1242⟩,
    ⟨.both (.slice 24 8 4#8) (.slice 13 9 164#9), 1243⟩,
    ⟨.both (.slice 24 8 4#8) (.slice 13 9 104#9), 1244⟩,
    ⟨.both (.slice 24 8 4#8) (.slice 13 9 96#9), 1245⟩,
    ⟨.both (.slice 24 8 4#8) (.slice 13 9 168#9), 1246⟩,
    ⟨.both (.slice 24 8 4#8) (.slice 13 9 160#9), 1247⟩,
    ⟨.both (.slice 24 8 4#8) (.slice 13 9 184#9), 1248⟩,
    ⟨.both (.slice 24 8 4#8) (.slice 13 9 176#9), 1249⟩,
    ⟨.both (.slice 24 8 4#8) (.slice 13 9 72#9), 1250⟩,
    ⟨.both (.slice 24 8 4#8) (.slice 13 9 64#9), 1251⟩,
    ⟨.both (.slice 24 8 4#8) (.slice 13 9 88#9), 1252⟩,
    ⟨.both (.slice 24 8 4#8) (.slice 13 9 80#9), 1253⟩,
    ⟨.both (.slice 24 8 4#8) (.slice 13 9 152#9), 1254⟩,
    ⟨.both (.slice 24 8 4#8) (.slice 13 9 144#9), 1255⟩,
    ⟨.both (.slice 24 8 37#8) (.both (.slice 21 1 1#1) (.both (.slice 13 3 0#3) (.both (.slice 10 2
        3#2) (.slice 4 1 0#1)))), 1256⟩,
    ⟨.both (.slice 24 8 37#8) (.both (.slice 21 1 1#1) (.both (.slice 13 3 0#3) (.both (.slice 10 2
        3#2) (.slice 4 1 1#1)))), 1257⟩,
    ⟨.both (.slice 24 8 37#8) (.both (.slice 21 1 1#1) (.both (.slice 13 3 0#3) (.both (.slice 10 2
        1#2) (.slice 4 1 0#1)))), 1258⟩,
    ⟨.both (.slice 24 8 37#8) (.both (.slice 21 1 1#1) (.both (.slice 13 3 0#3) (.both (.slice 10 2
        1#2) (.slice 4 1 1#1)))), 1259⟩,
    ⟨.both (.slice 24 8 37#8) (.both (.slice 21 1 1#1) (.both (.slice 13 3 0#3) (.both (.slice 10 2
        2#2) (.slice 4 1 1#1)))), 1260⟩,
    ⟨.both (.slice 24 8 37#8) (.both (.slice 21 1 1#1) (.both (.slice 13 3 0#3) (.both (.slice 10 2
        2#2) (.slice 4 1 0#1)))), 1261⟩,
    ⟨.both (.slice 24 8 37#8) (.both (.slice 21 1 1#1) (.both (.slice 13 3 0#3) (.both (.slice 10 2
        0#2) (.slice 4 1 1#1)))), 1262⟩,
    ⟨.both (.slice 24 8 37#8) (.both (.slice 21 1 1#1) (.both (.slice 13 3 0#3) (.both (.slice 10 2
        0#2) (.slice 4 1 0#1)))), 1263⟩
  ]

noncomputable def actions {real : Type} [Sail.SailReal real] (pc : Int) (w : BitVec
    32) : List (SailM Unit) :=
  [
    (decode_ADD_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 5 5) (fld w 0 5)),
    (decode_AND_Z_ZZ__ (fld w 16 5) (fld w 5 5) (fld w 0 5)),
    (decode_BIC_Z_ZZ__ (fld w 16 5) (fld w 5 5) (fld w 0 5)),
    (decode_EOR_Z_ZZ__ (fld w 16 5) (fld w 5 5) (fld w 0 5)),
    (decode_ORR_Z_ZZ__ (fld w 16 5) (fld w 5 5) (fld w 0 5)),
    (decode_SUB_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 5 5) (fld w 0 5)),
    (decode_ADD_Z_P_ZZ__ (fld w 22 2) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_AND_Z_P_ZZ__ (fld w 22 2) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_BIC_Z_P_ZZ__ (fld w 22 2) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_EOR_Z_P_ZZ__ (fld w 22 2) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LSL_Z_P_ZZ__ (fld w 22 2) (fld w 18 1) (fld w 17 1) (fld w 16 1) (fld w 10 3) (fld w 5
        5) (fld w 0 5)),
    (decode_LSLR_Z_P_ZZ__ (fld w 22 2) (fld w 18 1) (fld w 17 1) (fld w 16 1) (fld w 10 3) (fld w 5
        5) (fld w 0 5)),
    (decode_MUL_Z_P_ZZ__ (fld w 22 2) (fld w 17 1) (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0
        5)),
    (decode_ORR_Z_P_ZZ__ (fld w 22 2) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_SUB_Z_P_ZZ__ (fld w 22 2) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_SUBR_Z_P_ZZ__ (fld w 22 2) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LSR_Z_P_ZZ__ (fld w 22 2) (fld w 18 1) (fld w 17 1) (fld w 16 1) (fld w 10 3) (fld w 5
        5) (fld w 0 5)),
    (decode_ASR_Z_P_ZZ__ (fld w 22 2) (fld w 18 1) (fld w 17 1) (fld w 16 1) (fld w 10 3) (fld w 5
        5) (fld w 0 5)),
    (decode_LSRR_Z_P_ZZ__ (fld w 22 2) (fld w 18 1) (fld w 17 1) (fld w 16 1) (fld w 10 3) (fld w 5
        5) (fld w 0 5)),
    (decode_ASRR_Z_P_ZZ__ (fld w 22 2) (fld w 18 1) (fld w 17 1) (fld w 16 1) (fld w 10 3) (fld w 5
        5) (fld w 0 5)),
    (decode_UABD_Z_P_ZZ__ (fld w 22 2) (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_SABD_Z_P_ZZ__ (fld w 22 2) (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_UDIV_Z_P_ZZ__ (fld w 22 2) (fld w 17 1) (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0
        5)),
    (decode_SDIV_Z_P_ZZ__ (fld w 22 2) (fld w 17 1) (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0
        5)),
    (decode_UDIVR_Z_P_ZZ__ (fld w 22 2) (fld w 17 1) (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0
        5)),
    (decode_SDIVR_Z_P_ZZ__ (fld w 22 2) (fld w 17 1) (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0
        5)),
    (decode_UMAX_Z_P_ZZ__ (fld w 22 2) (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_SMAX_Z_P_ZZ__ (fld w 22 2) (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_UMIN_Z_P_ZZ__ (fld w 22 2) (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_SMIN_Z_P_ZZ__ (fld w 22 2) (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_UMULH_Z_P_ZZ__ (fld w 22 2) (fld w 17 1) (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0
        5)),
    (decode_SMULH_Z_P_ZZ__ (fld w 22 2) (fld w 17 1) (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0
        5)),
    (decode_WHILELO_P_P_RR__ (fld w 22 2) (fld w 16 5) (fld w 12 1) (fld w 11 1) (fld w 10 1) (fld w
        5 5) (fld w 4 1) (fld w 0 4)),
    (decode_WHILELS_P_P_RR__ (fld w 22 2) (fld w 16 5) (fld w 12 1) (fld w 11 1) (fld w 10 1) (fld w
        5 5) (fld w 4 1) (fld w 0 4)),
    (decode_WHILELT_P_P_RR__ (fld w 22 2) (fld w 16 5) (fld w 12 1) (fld w 11 1) (fld w 10 1) (fld w
        5 5) (fld w 4 1) (fld w 0 4)),
    (decode_WHILELE_P_P_RR__ (fld w 22 2) (fld w 16 5) (fld w 12 1) (fld w 11 1) (fld w 10 1) (fld w
        5 5) (fld w 4 1) (fld w 0 4)),
    (decode_WHILEHI_P_P_RR__ (fld w 22 2) (fld w 16 5) (fld w 12 1) (fld w 11 1) (fld w 10 1) (fld w
        5 5) (fld w 4 1) (fld w 0 4)),
    (decode_WHILEHS_P_P_RR__ (fld w 22 2) (fld w 16 5) (fld w 12 1) (fld w 11 1) (fld w 10 1) (fld w
        5 5) (fld w 4 1) (fld w 0 4)),
    (decode_WHILEGT_P_P_RR__ (fld w 22 2) (fld w 16 5) (fld w 12 1) (fld w 11 1) (fld w 10 1) (fld w
        5 5) (fld w 4 1) (fld w 0 4)),
    (decode_WHILEGE_P_P_RR__ (fld w 22 2) (fld w 16 5) (fld w 12 1) (fld w 11 1) (fld w 10 1) (fld w
        5 5) (fld w 4 1) (fld w 0 4))
  ]

noncomputable def entries {real : Type} [Sail.SailReal real] (pc : Int) (word : BitVec
    32) : List Arm :=
  routes.zipWith (fun r a => ⟨r, a⟩) (actions (real := real) pc word)

theorem entries_routes {real : Type} [Sail.SailReal real] (pc : Int) (word : BitVec 32) :
    (entries (real := real) pc word).map Arm.route = routes := by
  rfl

theorem exactSegment {real : Type} [Sail.SailReal real] (pc : Int) (word : BitVec 32) :
    __DecodeA64_SVE__seg4 (real := real) pc word = runSegment word (entries (real :=
        real) pc word) := by
  unfold __DecodeA64_SVE__seg4 entries routes actions
  simp (config := {decide := true}) only [List.zipWith, runSegment, fld, Guard.test,
    Sail.BitVec.extractLsb, BitVec.extractLsb, Sail.BitVec.castWidth_eq, Nat.reduceSub,
        Nat.reduceAdd,
    singletonSlice, BitVec.extractLsb'_eq_self, Bool.and_assoc, Bool.or_assoc] <;> rfl

end IsaWitness.ModelIface.Decode.Groups.SVE.S04
