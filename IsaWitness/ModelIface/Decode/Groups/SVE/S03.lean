/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.SimdRouting

@[expose] public section

/-! Scratch probe: SVE segment 3 as a route table (D776). -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode.SimdRouting
set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.Groups.SVE.S03

def routes : List Route :=
  [
    ⟨.both (.slice 21 11 807#11) (.both (.slice 12 4 6#4) (.slice 10 1 1#1)), 1172⟩,
    ⟨.both (.slice 21 11 803#11) (.slice 10 6 32#6), 1173⟩,
    ⟨.both (.slice 21 11 803#11) (.slice 10 6 16#6), 1174⟩,
    ⟨.both (.slice 21 11 801#11) (.slice 10 6 32#6), 1175⟩,
    ⟨.both (.slice 21 11 801#11) (.slice 10 6 16#6), 1176⟩,
    ⟨.slice 13 19 207957#19, 1177⟩,
    ⟨.slice 13 19 205909#19, 1178⟩,
    ⟨.both (.slice 21 11 805#11) (.slice 10 6 57#6), 1179⟩,
    ⟨.both (.slice 21 11 807#11) (.slice 10 6 57#6), 1180⟩,
    ⟨.both (.slice 21 11 803#11) (.slice 10 6 57#6), 1181⟩,
    ⟨.both (.slice 19 13 3235#13) (.slice 13 4 5#4), 1182⟩,
    ⟨.slice 13 19 206421#19, 1183⟩,
    ⟨.slice 13 19 205893#19, 1184⟩,
    ⟨.slice 13 19 206429#19, 1185⟩,
    ⟨.slice 13 19 205901#19, 1186⟩,
    ⟨.slice 13 19 206933#19, 1187⟩,
    ⟨.slice 13 19 204885#19, 1188⟩,
    ⟨.both (.slice 24 8 100#8) (.both (.slice 21 1 1#1) (.slice 10 6 9#6)), 1189⟩,
    ⟨.both (.slice 24 8 100#8) (.slice 13 9 133#9), 1190⟩,
    ⟨.both (.slice 24 8 100#8) (.slice 13 9 165#9), 1191⟩,
    ⟨.both (.slice 24 8 100#8) (.slice 13 9 173#9), 1192⟩,
    ⟨.both (.slice 24 8 100#8) (.slice 13 9 181#9), 1193⟩,
    ⟨.both (.slice 24 8 100#8) (.slice 13 9 189#9), 1194⟩,
    ⟨.both (.slice 21 11 808#11) (.slice 10 6 0#6), 1195⟩,
    ⟨.both (.slice 21 11 808#11) (.slice 10 6 2#6), 1196⟩,
    ⟨.both (.slice 21 11 808#11) (.slice 10 6 1#6), 1197⟩,
    ⟨.slice 13 19 206852#19, 1198⟩,
    ⟨.slice 13 19 206868#19, 1199⟩,
    ⟨.slice 13 19 206860#19, 1200⟩,
    ⟨.both (.slice 21 11 809#11) (.slice 13 3 0#3), 1201⟩,
    ⟨.both (.slice 21 11 809#11) (.slice 13 3 1#3), 1202⟩,
    ⟨.both (.slice 23 9 200#9) (.both (.slice 21 1 1#1) (.slice 10 6 2#6)), 1203⟩,
    ⟨.both (.slice 23 9 200#9) (.both (.slice 21 1 1#1) (.slice 10 6 3#6)), 1204⟩,
    ⟨.both (.slice 23 9 200#9) (.both (.slice 21 1 1#1) (.slice 10 6 10#6)), 1205⟩,
    ⟨.slice 13 19 206884#19, 1206⟩,
    ⟨.slice 13 19 206892#19, 1207⟩,
    ⟨.slice 13 19 206900#19, 1208⟩,
    ⟨.slice 13 19 206908#19, 1209⟩,
    ⟨.both (.slice 21 11 801#11) (.slice 10 6 9#6), 1210⟩,
    ⟨.both (.slice 21 11 35#11) (.slice 12 4 10#4), 1211⟩,
    ⟨.both (.slice 21 11 33#11) (.slice 12 4 10#4), 1212⟩,
    ⟨.both (.slice 23 9 9#9) (.both (.slice 21 1 1#1) (.slice 12 4 10#4)), 1213⟩,
    ⟨.both (.slice 24 8 37#8) (.slice 14 8 131#8), 1214⟩,
    ⟨.both (.slice 24 8 37#8) (.slice 14 8 135#8), 1215⟩,
    ⟨.both (.slice 24 8 37#8) (.slice 14 8 143#8), 1216⟩,
    ⟨.both (.slice 24 8 37#8) (.slice 13 9 390#9), 1217⟩,
    ⟨.both (.slice 24 8 37#8) (.slice 13 9 334#9), 1218⟩,
    ⟨.both (.slice 24 8 37#8) (.slice 13 9 326#9), 1219⟩,
    ⟨.both (.slice 24 8 37#8) (.slice 13 9 350#9), 1220⟩,
    ⟨.both (.slice 24 8 37#8) (.slice 13 9 342#9), 1221⟩,
    ⟨.both (.slice 21 11 35#11) (.slice 11 5 10#5), 1222⟩,
    ⟨.both (.slice 21 11 33#11) (.slice 11 5 10#5), 1223⟩
  ]

noncomputable def actions {real : Type} [Sail.SailReal real] (pc : Int) (w : BitVec
    32) : List (SailM Unit) :=
  [
    (decode_BFMLSLT_Z_ZZZi__ (fld w 22 1) (fld w 19 2) (fld w 16 3) (fld w 13 1) (fld w 11 1) (fld w
        10 1) (fld w 5 5) (fld w 0 5)),
    (decode_BFDOT_Z_ZZZ__ (fld w 16 5) (fld w 5 5) (fld w 0 5)),
    (decode_BFDOT_Z_ZZZi__ (fld w 19 2) (fld w 16 3) (fld w 5 5) (fld w 0 5)),
    (decode_FDOT_Z_ZZZ__ (fld w 16 5) (fld w 5 5) (fld w 0 5)),
    (decode_FDOT_Z_ZZZi__ (fld w 19 2) (fld w 16 3) (fld w 5 5) (fld w 0 5)),
    (decode_BFCVT_Z_P_Z_S2BF (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_BFCVTNT_Z_P_Z_S2BF (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_FMMLA_Z_ZZZ_S (fld w 16 5) (fld w 5 5) (fld w 0 5)),
    (decode_FMMLA_Z_ZZZ_D (fld w 16 5) (fld w 5 5) (fld w 0 5)),
    (decode_BFMMLA_Z_ZZZ__ (fld w 16 5) (fld w 5 5) (fld w 0 5)),
    (decode_FLOGB_Z_P_Z__ (fld w 17 2) (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_FCVTNT_Z_P_Z_D2S (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_FCVTNT_Z_P_Z_S2H (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_FCVTLT_Z_P_Z_S2D (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_FCVTLT_Z_P_Z_H2S (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_FCVTX_Z_P_Z_D2S (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_FCVTXNT_Z_P_Z_D2S (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_FCLAMP_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 5 5) (fld w 0 5)),
    (decode_FADDQV_Z_P_Z__ (fld w 22 2) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_FMAXNMQV_Z_P_Z__ (fld w 22 2) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_FMINNMQV_Z_P_Z__ (fld w 22 2) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_FMAXQV_Z_P_Z__ (fld w 22 2) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_FMINQV_Z_P_Z__ (fld w 22 2) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_BFADD_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 5 5) (fld w 0 5)),
    (decode_BFMUL_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 5 5) (fld w 0 5)),
    (decode_BFSUB_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 5 5) (fld w 0 5)),
    (decode_BFADD_Z_P_ZZ__ (fld w 22 2) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_BFMUL_Z_P_ZZ__ (fld w 22 2) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_BFSUB_Z_P_ZZ__ (fld w 22 2) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_BFMLA_Z_P_ZZZ__ (fld w 22 2) (fld w 16 5) (fld w 13 1) (fld w 10 3) (fld w 5 5) (fld w 0
        5)),
    (decode_BFMLS_Z_P_ZZZ__ (fld w 22 2) (fld w 16 5) (fld w 13 1) (fld w 10 3) (fld w 5 5) (fld w 0
        5)),
    (decode_BFMLA_Z_ZZZi_H (fld w 22 1) (fld w 19 2) (fld w 16 3) (fld w 10 1) (fld w 5 5) (fld w 0
        5)),
    (decode_BFMLS_Z_ZZZi_H (fld w 22 1) (fld w 19 2) (fld w 16 3) (fld w 10 1) (fld w 5 5) (fld w 0
        5)),
    (decode_BFMUL_Z_ZZi_H (fld w 22 1) (fld w 19 2) (fld w 16 3) (fld w 5 5) (fld w 0 5)),
    (decode_BFMAXNM_Z_P_ZZ__ (fld w 22 2) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_BFMINNM_Z_P_ZZ__ (fld w 22 2) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_BFMAX_Z_P_ZZ__ (fld w 22 2) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_BFMIN_Z_P_ZZ__ (fld w 22 2) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_BFCLAMP_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 5 5) (fld w 0 5)),
    (decode_ADR_Z_AZ_D_u32_scaled (fld w 16 5) (fld w 10 2) (fld w 5 5) (fld w 0 5)),
    (decode_ADR_Z_AZ_D_s32_scaled (fld w 16 5) (fld w 10 2) (fld w 5 5) (fld w 0 5)),
    (decode_ADR_Z_AZ_SD_same_scaled (fld w 22 1) (fld w 16 5) (fld w 10 2) (fld w 5 5) (fld w 0 5)),
    (decode_ADD_Z_ZI__ (fld w 22 2) (fld w 13 1) (fld w 5 8) (fld w 0 5)),
    (decode_SUB_Z_ZI__ (fld w 22 2) (fld w 13 1) (fld w 5 8) (fld w 0 5)),
    (decode_SUBR_Z_ZI__ (fld w 22 2) (fld w 13 1) (fld w 5 8) (fld w 0 5)),
    (decode_MUL_Z_ZI__ (fld w 22 2) (fld w 5 8) (fld w 0 5)),
    (decode_UMAX_Z_ZI__ (fld w 22 2) (fld w 16 1) (fld w 5 8) (fld w 0 5)),
    (decode_SMAX_Z_ZI__ (fld w 22 2) (fld w 16 1) (fld w 5 8) (fld w 0 5)),
    (decode_UMIN_Z_ZI__ (fld w 22 2) (fld w 16 1) (fld w 5 8) (fld w 0 5)),
    (decode_SMIN_Z_ZI__ (fld w 22 2) (fld w 16 1) (fld w 5 8) (fld w 0 5)),
    (decode_ADDPL_R_RI__ (fld w 16 5) (fld w 5 6) (fld w 0 5)),
    (decode_ADDVL_R_RI__ (fld w 16 5) (fld w 5 6) (fld w 0 5))
  ]

noncomputable def entries {real : Type} [Sail.SailReal real] (pc : Int) (word : BitVec
    32) : List Arm :=
  routes.zipWith (fun r a => ⟨r, a⟩) (actions (real := real) pc word)

theorem entries_routes {real : Type} [Sail.SailReal real] (pc : Int) (word : BitVec 32) :
    (entries (real := real) pc word).map Arm.route = routes := by
  rfl

theorem exactSegment {real : Type} [Sail.SailReal real] (pc : Int) (word : BitVec 32) :
    __DecodeA64_SVE__seg3 (real := real) pc word = runSegment word (entries (real :=
        real) pc word) := by
  unfold __DecodeA64_SVE__seg3 entries routes actions
  simp (config := {decide := true}) only [List.zipWith, runSegment, fld, Guard.test,
    Sail.BitVec.extractLsb, BitVec.extractLsb, Sail.BitVec.castWidth_eq, Nat.reduceSub,
        Nat.reduceAdd,
    singletonSlice, BitVec.extractLsb'_eq_self, Bool.and_assoc, Bool.or_assoc] <;> rfl

end IsaWitness.ModelIface.Decode.Groups.SVE.S03
