/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.SimdRouting

@[expose] public section

/-! Scratch probe: SVE segment 0 as a route table (D776). -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode.SimdRouting
set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.Groups.SVE.S00

def routes : List Route :=
  [
    ⟨.both (.slice 24 8 101#8) (.both (.slice 13 9 196#9) (.slice 6 4 0#4)), 1037⟩,
    ⟨.both (.slice 24 8 101#8) (.both (.slice 13 9 204#9) (.slice 6 4 0#4)), 1038⟩,
    ⟨.both (.slice 24 8 101#8) (.both (.slice 13 9 212#9) (.slice 6 4 0#4)), 1039⟩,
    ⟨.both (.slice 24 8 101#8) (.both (.slice 13 9 220#9) (.slice 6 4 0#4)), 1040⟩,
    ⟨.both (.slice 24 8 101#8) (.both (.slice 13 9 228#9) (.slice 6 4 0#4)), 1041⟩,
    ⟨.both (.slice 24 8 101#8) (.both (.slice 13 9 236#9) (.slice 6 4 0#4)), 1042⟩,
    ⟨.both (.slice 24 8 101#8) (.both (.slice 13 9 244#9) (.slice 6 4 0#4)), 1043⟩,
    ⟨.both (.slice 24 8 101#8) (.both (.slice 13 9 252#9) (.slice 6 4 0#4)), 1044⟩,
    ⟨.both (.slice 24 8 101#8) (.both (.slice 13 9 129#9) (.slice 4 1 0#1)), 1045⟩,
    ⟨.both (.slice 24 8 101#8) (.both (.slice 13 9 129#9) (.slice 4 1 1#1)), 1046⟩,
    ⟨.both (.slice 24 8 101#8) (.both (.slice 13 9 137#9) (.slice 4 1 0#1)), 1047⟩,
    ⟨.both (.slice 24 8 101#8) (.both (.slice 13 9 137#9) (.slice 4 1 1#1)), 1048⟩,
    ⟨.both (.slice 24 8 101#8) (.both (.slice 13 9 145#9) (.slice 4 1 0#1)), 1049⟩,
    ⟨.both (.slice 24 8 101#8) (.both (.slice 13 9 153#9) (.slice 4 1 0#1)), 1050⟩,
    ⟨.both (.slice 24 8 101#8) (.slice 13 9 193#9), 1051⟩,
    ⟨.slice 13 19 208637#19, 1052⟩,
    ⟨.slice 13 19 208589#19, 1053⟩,
    ⟨.slice 13 19 208109#19, 1054⟩,
    ⟨.slice 13 19 208621#19, 1055⟩,
    ⟨.slice 13 19 208629#19, 1056⟩,
    ⟨.slice 13 19 208581#19, 1057⟩,
    ⟨.slice 13 19 208101#19, 1058⟩,
    ⟨.slice 13 19 208613#19, 1059⟩,
    ⟨.slice 13 19 207573#19, 1060⟩,
    ⟨.slice 13 19 207589#19, 1061⟩,
    ⟨.slice 13 19 207605#19, 1062⟩,
    ⟨.slice 13 19 207581#19, 1063⟩,
    ⟨.slice 13 19 207597#19, 1064⟩,
    ⟨.slice 13 19 207613#19, 1065⟩,
    ⟨.slice 13 19 207509#19, 1066⟩,
    ⟨.slice 13 19 207525#19, 1067⟩,
    ⟨.slice 13 19 207541#19, 1068⟩,
    ⟨.slice 13 19 207517#19, 1069⟩,
    ⟨.slice 13 19 207533#19, 1070⟩,
    ⟨.slice 13 19 207549#19, 1071⟩,
    ⟨.slice 13 19 208469#19, 1072⟩,
    ⟨.slice 13 19 208453#19, 1073⟩,
    ⟨.slice 13 19 208477#19, 1074⟩,
    ⟨.slice 13 19 208461#19, 1075⟩,
    ⟨.slice 13 19 207949#19, 1076⟩,
    ⟨.slice 13 19 207941#19, 1077⟩,
    ⟨.both (.slice 24 8 101#8) (.slice 10 12 908#12), 1078⟩,
    ⟨.both (.slice 24 8 101#8) (.slice 10 12 972#12), 1079⟩,
    ⟨.both (.slice 24 8 101#8) (.slice 13 9 101#9), 1080⟩,
    ⟨.both (.slice 24 8 101#8) (.slice 13 9 109#9), 1081⟩,
    ⟨.both (.slice 24 8 101#8) (.slice 13 9 37#9), 1082⟩,
    ⟨.both (.slice 24 8 101#8) (.slice 13 9 61#9), 1083⟩,
    ⟨.both (.slice 24 8 101#8) (.slice 13 9 21#9), 1084⟩,
    ⟨.both (.slice 24 8 101#8) (.slice 13 9 5#9), 1085⟩,
    ⟨.both (.slice 24 8 101#8) (.slice 13 9 13#9), 1086⟩,
    ⟨.both (.slice 24 8 101#8) (.slice 13 9 53#9), 1087⟩
  ]

noncomputable def actions {real : Type} [Sail.SailReal real] (pc : Int) (w : BitVec
    32) : List (SailM Unit) :=
  [
    (decode_FADD_Z_P_ZS__ (fld w 22 2) (fld w 10 3) (fld w 5 1) (fld w 0 5)),
    (decode_FSUB_Z_P_ZS__ (fld w 22 2) (fld w 10 3) (fld w 5 1) (fld w 0 5)),
    (decode_FMUL_Z_P_ZS__ (fld w 22 2) (fld w 10 3) (fld w 5 1) (fld w 0 5)),
    (decode_FSUBR_Z_P_ZS__ (fld w 22 2) (fld w 10 3) (fld w 5 1) (fld w 0 5)),
    (decode_FMAXNM_Z_P_ZS__ (fld w 22 2) (fld w 10 3) (fld w 5 1) (fld w 0 5)),
    (decode_FMINNM_Z_P_ZS__ (fld w 22 2) (fld w 10 3) (fld w 5 1) (fld w 0 5)),
    (decode_FMAX_Z_P_ZS__ (fld w 22 2) (fld w 10 3) (fld w 5 1) (fld w 0 5)),
    (decode_FMIN_Z_P_ZS__ (fld w 22 2) (fld w 10 3) (fld w 5 1) (fld w 0 5)),
    (decode_FCMGE_P_P_Z0__ (fld w 22 2) (fld w 17 1) (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 4
        1) (fld w 0 4)),
    (decode_FCMGT_P_P_Z0__ (fld w 22 2) (fld w 17 1) (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 4
        1) (fld w 0 4)),
    (decode_FCMLT_P_P_Z0__ (fld w 22 2) (fld w 17 1) (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 4
        1) (fld w 0 4)),
    (decode_FCMLE_P_P_Z0__ (fld w 22 2) (fld w 17 1) (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 4
        1) (fld w 0 4)),
    (decode_FCMEQ_P_P_Z0__ (fld w 22 2) (fld w 17 1) (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 4
        1) (fld w 0 4)),
    (decode_FCMNE_P_P_Z0__ (fld w 22 2) (fld w 17 1) (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 4
        1) (fld w 0 4)),
    (decode_FADDA_V_P_Z__ (fld w 22 2) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_FCVTZU_Z_P_Z_D2X (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_FCVTZU_Z_P_Z_D2W (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_FCVTZU_Z_P_Z_S2W (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_FCVTZU_Z_P_Z_S2X (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_FCVTZS_Z_P_Z_D2X (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_FCVTZS_Z_P_Z_D2W (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_FCVTZS_Z_P_Z_S2W (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_FCVTZS_Z_P_Z_S2X (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_FCVTZS_Z_P_Z_FP162H (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_FCVTZS_Z_P_Z_FP162W (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_FCVTZS_Z_P_Z_FP162X (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_FCVTZU_Z_P_Z_FP162H (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_FCVTZU_Z_P_Z_FP162W (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_FCVTZU_Z_P_Z_FP162X (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_SCVTF_Z_P_Z_H2FP16 (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_SCVTF_Z_P_Z_W2FP16 (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_SCVTF_Z_P_Z_X2FP16 (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_UCVTF_Z_P_Z_H2FP16 (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_UCVTF_Z_P_Z_W2FP16 (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_UCVTF_Z_P_Z_X2FP16 (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_FCVT_Z_P_Z_D2S (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_FCVT_Z_P_Z_D2H (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_FCVT_Z_P_Z_S2D (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_FCVT_Z_P_Z_H2D (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_FCVT_Z_P_Z_H2S (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_FCVT_Z_P_Z_S2H (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_FRECPE_Z_Z__ (fld w 22 2) (fld w 5 5) (fld w 0 5)),
    (decode_FRSQRTE_Z_Z__ (fld w 22 2) (fld w 5 5) (fld w 0 5)),
    (decode_FRECPX_Z_P_Z__ (fld w 22 2) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_FSQRT_Z_P_Z__ (fld w 22 2) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_FRINTA_Z_P_Z__ (fld w 22 2) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_FRINTI_Z_P_Z__ (fld w 22 2) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_FRINTM_Z_P_Z__ (fld w 22 2) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_FRINTN_Z_P_Z__ (fld w 22 2) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_FRINTP_Z_P_Z__ (fld w 22 2) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_FRINTX_Z_P_Z__ (fld w 22 2) (fld w 10 3) (fld w 5 5) (fld w 0 5))
  ]

noncomputable def entries {real : Type} [Sail.SailReal real] (pc : Int) (word : BitVec
    32) : List Arm :=
  routes.zipWith (fun r a => ⟨r, a⟩) (actions (real := real) pc word)

theorem entries_routes {real : Type} [Sail.SailReal real] (pc : Int) (word : BitVec 32) :
    (entries (real := real) pc word).map Arm.route = routes := by
  rfl

theorem exactSegment {real : Type} [Sail.SailReal real] (pc : Int) (word : BitVec 32) :
    __DecodeA64_SVE__seg0 (real := real) pc word = runSegment word (entries (real :=
        real) pc word) := by
  unfold __DecodeA64_SVE__seg0 entries routes actions
  simp (config := {decide := true}) only [List.zipWith, runSegment, fld, Guard.test,
    Sail.BitVec.extractLsb, BitVec.extractLsb, Sail.BitVec.castWidth_eq, Nat.reduceSub,
        Nat.reduceAdd,
    singletonSlice, BitVec.extractLsb'_eq_self, Bool.and_assoc, Bool.or_assoc] <;> rfl

end IsaWitness.ModelIface.Decode.Groups.SVE.S00
