/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.SimdRouting

@[expose] public section

/-! Scratch probe: SVE segment 2 as a route table (D776). -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode.SimdRouting
set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.Groups.SVE.S02

def routes : List Route :=
  [
    ⟨.both (.slice 24 8 101#8) (.both (.slice 21 1 0#1) (.slice 10 6 1#6)), 1132⟩,
    ⟨.both (.slice 24 8 101#8) (.both (.slice 21 1 0#1) (.slice 10 6 3#6)), 1133⟩,
    ⟨.both (.slice 24 8 101#8) (.both (.slice 21 1 0#1) (.slice 10 6 6#6)), 1134⟩,
    ⟨.both (.slice 24 8 101#8) (.both (.slice 21 1 0#1) (.slice 10 6 7#6)), 1135⟩,
    ⟨.both (.slice 24 8 4#8) (.both (.slice 21 1 1#1) (.slice 10 6 44#6)), 1136⟩,
    ⟨.both (.slice 24 8 4#8) (.slice 10 12 2094#12), 1137⟩,
    ⟨.both (.slice 24 8 101#8) (.both (.slice 19 3 2#3) (.slice 10 6 32#6)), 1138⟩,
    ⟨.both (.slice 24 8 100#8) (.both (.slice 17 5 0#5) (.slice 13 3 4#3)), 1139⟩,
    ⟨.both (.slice 24 8 100#8) (.both (.slice 21 1 0#1) (.slice 15 1 0#1)), 1140⟩,
    ⟨.both (.slice 21 11 805#11) (.slice 12 4 1#4), 1141⟩,
    ⟨.both (.slice 21 11 807#11) (.slice 12 4 1#4), 1142⟩,
    ⟨.both (.slice 23 9 200#9) (.both (.slice 21 1 1#1) (.slice 10 6 8#6)), 1143⟩,
    ⟨.both (.slice 23 9 200#9) (.both (.slice 21 1 1#1) (.slice 10 6 0#6)), 1144⟩,
    ⟨.both (.slice 23 9 200#9) (.both (.slice 21 1 1#1) (.slice 10 6 1#6)), 1145⟩,
    ⟨.both (.slice 21 11 805#11) (.slice 10 6 8#6), 1146⟩,
    ⟨.both (.slice 21 11 805#11) (.slice 10 6 0#6), 1147⟩,
    ⟨.both (.slice 21 11 805#11) (.slice 10 6 1#6), 1148⟩,
    ⟨.both (.slice 21 11 807#11) (.slice 10 6 8#6), 1149⟩,
    ⟨.both (.slice 21 11 807#11) (.slice 10 6 0#6), 1150⟩,
    ⟨.both (.slice 21 11 807#11) (.slice 10 6 1#6), 1151⟩,
    ⟨.both (.slice 24 8 100#8) (.slice 13 9 132#9), 1152⟩,
    ⟨.both (.slice 24 8 100#8) (.slice 13 9 164#9), 1153⟩,
    ⟨.both (.slice 24 8 100#8) (.slice 13 9 180#9), 1154⟩,
    ⟨.both (.slice 24 8 100#8) (.slice 13 9 172#9), 1155⟩,
    ⟨.both (.slice 24 8 100#8) (.slice 13 9 188#9), 1156⟩,
    ⟨.both (.slice 21 11 805#11) (.slice 10 6 32#6), 1157⟩,
    ⟨.both (.slice 21 11 805#11) (.slice 10 6 33#6), 1158⟩,
    ⟨.both (.slice 21 11 805#11) (.slice 10 6 40#6), 1159⟩,
    ⟨.both (.slice 21 11 805#11) (.slice 10 6 41#6), 1160⟩,
    ⟨.both (.slice 21 11 805#11) (.both (.slice 12 4 4#4) (.slice 10 1 0#1)), 1161⟩,
    ⟨.both (.slice 21 11 805#11) (.both (.slice 12 4 4#4) (.slice 10 1 1#1)), 1162⟩,
    ⟨.both (.slice 21 11 805#11) (.both (.slice 12 4 6#4) (.slice 10 1 0#1)), 1163⟩,
    ⟨.both (.slice 21 11 805#11) (.both (.slice 12 4 6#4) (.slice 10 1 1#1)), 1164⟩,
    ⟨.both (.slice 21 11 807#11) (.slice 10 6 32#6), 1165⟩,
    ⟨.both (.slice 21 11 807#11) (.slice 10 6 33#6), 1166⟩,
    ⟨.both (.slice 21 11 807#11) (.slice 10 6 40#6), 1167⟩,
    ⟨.both (.slice 21 11 807#11) (.slice 10 6 41#6), 1168⟩,
    ⟨.both (.slice 21 11 807#11) (.both (.slice 12 4 4#4) (.slice 10 1 0#1)), 1169⟩,
    ⟨.both (.slice 21 11 807#11) (.both (.slice 12 4 4#4) (.slice 10 1 1#1)), 1170⟩,
    ⟨.both (.slice 21 11 807#11) (.both (.slice 12 4 6#4) (.slice 10 1 0#1)), 1171⟩
  ]

noncomputable def actions {real : Type} [Sail.SailReal real] (pc : Int) (w : BitVec
    32) : List (SailM Unit) :=
  [
    (decode_FSUB_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 5 5) (fld w 0 5)),
    (decode_FTSMUL_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 5 5) (fld w 0 5)),
    (decode_FRECPS_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 5 5) (fld w 0 5)),
    (decode_FRSQRTS_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 5 5) (fld w 0 5)),
    (decode_FTSSEL_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 5 5) (fld w 0 5)),
    (decode_FEXPA_Z_Z__ (fld w 22 2) (fld w 5 5) (fld w 0 5)),
    (decode_FTMAD_Z_ZZI__ (fld w 22 2) (fld w 16 3) (fld w 5 5) (fld w 0 5)),
    (decode_FCADD_Z_P_ZZ__ (fld w 22 2) (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_FCMLA_Z_P_ZZZ__ (fld w 22 2) (fld w 16 5) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w 0
        5)),
    (decode_FCMLA_Z_ZZZi_H (fld w 22 2) (fld w 19 2) (fld w 16 3) (fld w 10 2) (fld w 5 5) (fld w 0
        5)),
    (decode_FCMLA_Z_ZZZi_S (fld w 22 2) (fld w 20 1) (fld w 16 4) (fld w 10 2) (fld w 5 5) (fld w 0
        5)),
    (decode_FMUL_Z_ZZi_H (fld w 22 1) (fld w 19 2) (fld w 16 3) (fld w 5 5) (fld w 0 5)),
    (decode_FMLA_Z_ZZZi_H (fld w 22 1) (fld w 19 2) (fld w 16 3) (fld w 10 1) (fld w 5 5) (fld w 0
        5)),
    (decode_FMLS_Z_ZZZi_H (fld w 22 1) (fld w 19 2) (fld w 16 3) (fld w 10 1) (fld w 5 5) (fld w 0
        5)),
    (decode_FMUL_Z_ZZi_S (fld w 22 2) (fld w 19 2) (fld w 16 3) (fld w 5 5) (fld w 0 5)),
    (decode_FMLA_Z_ZZZi_S (fld w 22 2) (fld w 19 2) (fld w 16 3) (fld w 10 1) (fld w 5 5) (fld w 0
        5)),
    (decode_FMLS_Z_ZZZi_S (fld w 22 2) (fld w 19 2) (fld w 16 3) (fld w 10 1) (fld w 5 5) (fld w 0
        5)),
    (decode_FMUL_Z_ZZi_D (fld w 22 2) (fld w 20 1) (fld w 16 4) (fld w 5 5) (fld w 0 5)),
    (decode_FMLA_Z_ZZZi_D (fld w 22 2) (fld w 20 1) (fld w 16 4) (fld w 10 1) (fld w 5 5) (fld w 0
        5)),
    (decode_FMLS_Z_ZZZi_D (fld w 22 2) (fld w 20 1) (fld w 16 4) (fld w 10 1) (fld w 5 5) (fld w 0
        5)),
    (decode_FADDP_Z_P_ZZ__ (fld w 22 2) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_FMAXNMP_Z_P_ZZ__ (fld w 22 2) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_FMAXP_Z_P_ZZ__ (fld w 22 2) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_FMINNMP_Z_P_ZZ__ (fld w 22 2) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_FMINP_Z_P_ZZ__ (fld w 22 2) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_FMLALB_Z_ZZZ__ (fld w 22 1) (fld w 16 5) (fld w 13 1) (fld w 10 1) (fld w 5 5) (fld w 0
        5)),
    (decode_FMLALT_Z_ZZZ__ (fld w 22 1) (fld w 16 5) (fld w 13 1) (fld w 10 1) (fld w 5 5) (fld w 0
        5)),
    (decode_FMLSLB_Z_ZZZ__ (fld w 22 1) (fld w 16 5) (fld w 13 1) (fld w 10 1) (fld w 5 5) (fld w 0
        5)),
    (decode_FMLSLT_Z_ZZZ__ (fld w 22 1) (fld w 16 5) (fld w 13 1) (fld w 10 1) (fld w 5 5) (fld w 0
        5)),
    (decode_FMLALB_Z_ZZZi_S (fld w 22 1) (fld w 19 2) (fld w 16 3) (fld w 13 1) (fld w 11 1) (fld w
        10 1) (fld w 5 5) (fld w 0 5)),
    (decode_FMLALT_Z_ZZZi_S (fld w 22 1) (fld w 19 2) (fld w 16 3) (fld w 13 1) (fld w 11 1) (fld w
        10 1) (fld w 5 5) (fld w 0 5)),
    (decode_FMLSLB_Z_ZZZi_S (fld w 22 1) (fld w 19 2) (fld w 16 3) (fld w 13 1) (fld w 11 1) (fld w
        10 1) (fld w 5 5) (fld w 0 5)),
    (decode_FMLSLT_Z_ZZZi_S (fld w 22 1) (fld w 19 2) (fld w 16 3) (fld w 13 1) (fld w 11 1) (fld w
        10 1) (fld w 5 5) (fld w 0 5)),
    (decode_BFMLALB_Z_ZZZ__ (fld w 22 1) (fld w 16 5) (fld w 13 1) (fld w 10 1) (fld w 5 5) (fld w 0
        5)),
    (decode_BFMLALT_Z_ZZZ__ (fld w 22 1) (fld w 16 5) (fld w 13 1) (fld w 10 1) (fld w 5 5) (fld w 0
        5)),
    (decode_BFMLSLB_Z_ZZZ__ (fld w 22 1) (fld w 16 5) (fld w 13 1) (fld w 10 1) (fld w 5 5) (fld w 0
        5)),
    (decode_BFMLSLT_Z_ZZZ__ (fld w 22 1) (fld w 16 5) (fld w 13 1) (fld w 10 1) (fld w 5 5) (fld w 0
        5)),
    (decode_BFMLALB_Z_ZZZi__ (fld w 22 1) (fld w 19 2) (fld w 16 3) (fld w 13 1) (fld w 11 1) (fld w
        10 1) (fld w 5 5) (fld w 0 5)),
    (decode_BFMLALT_Z_ZZZi__ (fld w 22 1) (fld w 19 2) (fld w 16 3) (fld w 13 1) (fld w 11 1) (fld w
        10 1) (fld w 5 5) (fld w 0 5)),
    (decode_BFMLSLB_Z_ZZZi__ (fld w 22 1) (fld w 19 2) (fld w 16 3) (fld w 13 1) (fld w 11 1) (fld w
        10 1) (fld w 5 5) (fld w 0 5))
  ]

noncomputable def entries {real : Type} [Sail.SailReal real] (pc : Int) (word : BitVec
    32) : List Arm :=
  routes.zipWith (fun r a => ⟨r, a⟩) (actions (real := real) pc word)

theorem entries_routes {real : Type} [Sail.SailReal real] (pc : Int) (word : BitVec 32) :
    (entries (real := real) pc word).map Arm.route = routes := by
  rfl

theorem exactSegment {real : Type} [Sail.SailReal real] (pc : Int) (word : BitVec 32) :
    __DecodeA64_SVE__seg2 (real := real) pc word = runSegment word (entries (real :=
        real) pc word) := by
  unfold __DecodeA64_SVE__seg2 entries routes actions
  simp (config := {decide := true}) only [List.zipWith, runSegment, fld, Guard.test,
    Sail.BitVec.extractLsb, BitVec.extractLsb, Sail.BitVec.castWidth_eq, Nat.reduceSub,
        Nat.reduceAdd,
    singletonSlice, BitVec.extractLsb'_eq_self, Bool.and_assoc, Bool.or_assoc] <;> rfl

end IsaWitness.ModelIface.Decode.Groups.SVE.S02
