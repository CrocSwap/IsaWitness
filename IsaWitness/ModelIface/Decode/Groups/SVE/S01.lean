/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.SimdRouting

@[expose] public section

/-! Scratch probe: SVE segment 1 as a route table (D776). -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode.SimdRouting
set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.Groups.SVE.S01

def routes : List Route :=
  [
    ⟨.both (.slice 24 8 101#8) (.slice 13 9 29#9), 1088⟩,
    ⟨.slice 13 19 208557#19, 1089⟩,
    ⟨.slice 13 19 208573#19, 1090⟩,
    ⟨.slice 13 19 208045#19, 1091⟩,
    ⟨.slice 13 19 208525#19, 1092⟩,
    ⟨.slice 13 19 208549#19, 1093⟩,
    ⟨.slice 13 19 208565#19, 1094⟩,
    ⟨.slice 13 19 208037#19, 1095⟩,
    ⟨.slice 13 19 208517#19, 1096⟩,
    ⟨.both (.slice 24 8 101#8) (.slice 13 9 68#9), 1097⟩,
    ⟨.both (.slice 24 8 101#8) (.slice 13 9 4#9), 1098⟩,
    ⟨.both (.slice 24 8 101#8) (.slice 13 9 108#9), 1099⟩,
    ⟨.both (.slice 24 8 101#8) (.slice 13 9 100#9), 1100⟩,
    ⟨.both (.slice 24 8 101#8) (.slice 13 9 36#9), 1101⟩,
    ⟨.both (.slice 24 8 101#8) (.slice 13 9 44#9), 1102⟩,
    ⟨.both (.slice 24 8 101#8) (.slice 13 9 52#9), 1103⟩,
    ⟨.both (.slice 24 8 101#8) (.slice 13 9 60#9), 1104⟩,
    ⟨.both (.slice 24 8 101#8) (.slice 13 9 20#9), 1105⟩,
    ⟨.both (.slice 24 8 101#8) (.slice 13 9 84#9), 1106⟩,
    ⟨.both (.slice 24 8 101#8) (.slice 13 9 76#9), 1107⟩,
    ⟨.both (.slice 24 8 101#8) (.slice 13 9 12#9), 1108⟩,
    ⟨.both (.slice 24 8 101#8) (.slice 13 9 28#9), 1109⟩,
    ⟨.both (.slice 24 8 101#8) (.slice 13 9 1#9), 1110⟩,
    ⟨.both (.slice 24 8 101#8) (.slice 13 9 33#9), 1111⟩,
    ⟨.both (.slice 24 8 101#8) (.slice 13 9 41#9), 1112⟩,
    ⟨.both (.slice 24 8 101#8) (.slice 13 9 49#9), 1113⟩,
    ⟨.both (.slice 24 8 101#8) (.slice 13 9 57#9), 1114⟩,
    ⟨.both (.slice 24 8 101#8) (.both (.slice 21 1 0#1) (.both (.slice 13 3 6#3) (.slice 4 1
        1#1))), 1115⟩,
    ⟨.both (.slice 24 8 101#8) (.both (.slice 21 1 0#1) (.both (.slice 13 3 7#3) (.slice 4 1
        1#1))), 1116⟩,
    ⟨.both (.slice 24 8 101#8) (.both (.slice 21 1 0#1) (.both (.slice 13 3 6#3) (.slice 4 1
        0#1))), 1117⟩,
    ⟨.both (.slice 24 8 101#8) (.both (.slice 21 1 0#1) (.both (.slice 13 3 2#3) (.slice 4 1
        0#1))), 1118⟩,
    ⟨.both (.slice 24 8 101#8) (.both (.slice 21 1 0#1) (.both (.slice 13 3 2#3) (.slice 4 1
        1#1))), 1119⟩,
    ⟨.both (.slice 24 8 101#8) (.both (.slice 21 1 0#1) (.both (.slice 13 3 3#3) (.slice 4 1
        0#1))), 1120⟩,
    ⟨.both (.slice 24 8 101#8) (.both (.slice 21 1 0#1) (.both (.slice 13 3 3#3) (.slice 4 1
        1#1))), 1121⟩,
    ⟨.both (.slice 24 8 101#8) (.both (.slice 21 1 1#1) (.slice 13 3 0#3)), 1122⟩,
    ⟨.both (.slice 24 8 101#8) (.both (.slice 21 1 1#1) (.slice 13 3 1#3)), 1123⟩,
    ⟨.both (.slice 24 8 101#8) (.both (.slice 21 1 1#1) (.slice 13 3 2#3)), 1124⟩,
    ⟨.both (.slice 24 8 101#8) (.both (.slice 21 1 1#1) (.slice 13 3 3#3)), 1125⟩,
    ⟨.both (.slice 24 8 101#8) (.both (.slice 21 1 1#1) (.slice 13 3 4#3)), 1126⟩,
    ⟨.both (.slice 24 8 101#8) (.both (.slice 21 1 1#1) (.slice 13 3 5#3)), 1127⟩,
    ⟨.both (.slice 24 8 101#8) (.both (.slice 21 1 1#1) (.slice 13 3 6#3)), 1128⟩,
    ⟨.both (.slice 24 8 101#8) (.both (.slice 21 1 1#1) (.slice 13 3 7#3)), 1129⟩,
    ⟨.both (.slice 24 8 101#8) (.both (.slice 21 1 0#1) (.slice 10 6 0#6)), 1130⟩,
    ⟨.both (.slice 24 8 101#8) (.both (.slice 21 1 0#1) (.slice 10 6 2#6)), 1131⟩
  ]

noncomputable def actions {real : Type} [Sail.SailReal real] (pc : Int) (w : BitVec
    32) : List (SailM Unit) :=
  [
    (decode_FRINTZ_Z_P_Z__ (fld w 22 2) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_UCVTF_Z_P_Z_X2S (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_UCVTF_Z_P_Z_X2D (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_UCVTF_Z_P_Z_W2S (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_UCVTF_Z_P_Z_W2D (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_SCVTF_Z_P_Z_X2S (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_SCVTF_Z_P_Z_X2D (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_SCVTF_Z_P_Z_W2S (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_SCVTF_Z_P_Z_W2D (fld w 16 1) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_FABD_Z_P_ZZ__ (fld w 22 2) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_FADD_Z_P_ZZ__ (fld w 22 2) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_FDIV_Z_P_ZZ__ (fld w 22 2) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_FDIVR_Z_P_ZZ__ (fld w 22 2) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_FMAXNM_Z_P_ZZ__ (fld w 22 2) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_FMINNM_Z_P_ZZ__ (fld w 22 2) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_FMAX_Z_P_ZZ__ (fld w 22 2) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_FMIN_Z_P_ZZ__ (fld w 22 2) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_FMUL_Z_P_ZZ__ (fld w 22 2) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_FMULX_Z_P_ZZ__ (fld w 22 2) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_FSCALE_Z_P_ZZ__ (fld w 22 2) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_FSUB_Z_P_ZZ__ (fld w 22 2) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_FSUBR_Z_P_ZZ__ (fld w 22 2) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_FADDV_V_P_Z__ (fld w 22 2) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_FMAXNMV_V_P_Z__ (fld w 22 2) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_FMINNMV_V_P_Z__ (fld w 22 2) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_FMAXV_V_P_Z__ (fld w 22 2) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_FMINV_V_P_Z__ (fld w 22 2) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_FACGE_P_P_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 4)),
    (decode_FACGT_P_P_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 4)),
    (decode_FCMUO_P_P_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 4)),
    (decode_FCMGE_P_P_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 13 1) (fld w 10 3) (fld w 5 5) (fld w 4
        1) (fld w 0 4)),
    (decode_FCMGT_P_P_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 13 1) (fld w 10 3) (fld w 5 5) (fld w 4
        1) (fld w 0 4)),
    (decode_FCMEQ_P_P_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 13 1) (fld w 10 3) (fld w 5 5) (fld w 4
        1) (fld w 0 4)),
    (decode_FCMNE_P_P_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 13 1) (fld w 10 3) (fld w 5 5) (fld w 4
        1) (fld w 0 4)),
    (decode_FMLA_Z_P_ZZZ__ (fld w 22 2) (fld w 16 5) (fld w 14 1) (fld w 13 1) (fld w 10 3) (fld w 5
        5) (fld w 0 5)),
    (decode_FMLS_Z_P_ZZZ__ (fld w 22 2) (fld w 16 5) (fld w 14 1) (fld w 13 1) (fld w 10 3) (fld w 5
        5) (fld w 0 5)),
    (decode_FNMLA_Z_P_ZZZ__ (fld w 22 2) (fld w 16 5) (fld w 14 1) (fld w 13 1) (fld w 10 3) (fld w
        5 5) (fld w 0 5)),
    (decode_FNMLS_Z_P_ZZZ__ (fld w 22 2) (fld w 16 5) (fld w 14 1) (fld w 13 1) (fld w 10 3) (fld w
        5 5) (fld w 0 5)),
    (decode_FMAD_Z_P_ZZZ__ (fld w 22 2) (fld w 16 5) (fld w 14 1) (fld w 13 1) (fld w 10 3) (fld w 5
        5) (fld w 0 5)),
    (decode_FMSB_Z_P_ZZZ__ (fld w 22 2) (fld w 16 5) (fld w 14 1) (fld w 13 1) (fld w 10 3) (fld w 5
        5) (fld w 0 5)),
    (decode_FNMAD_Z_P_ZZZ__ (fld w 22 2) (fld w 16 5) (fld w 14 1) (fld w 13 1) (fld w 10 3) (fld w
        5 5) (fld w 0 5)),
    (decode_FNMSB_Z_P_ZZZ__ (fld w 22 2) (fld w 16 5) (fld w 14 1) (fld w 13 1) (fld w 10 3) (fld w
        5 5) (fld w 0 5)),
    (decode_FADD_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 5 5) (fld w 0 5)),
    (decode_FMUL_Z_ZZ__ (fld w 22 2) (fld w 16 5) (fld w 5 5) (fld w 0 5))
  ]

noncomputable def entries {real : Type} [Sail.SailReal real] (pc : Int) (word : BitVec
    32) : List Arm :=
  routes.zipWith (fun r a => ⟨r, a⟩) (actions (real := real) pc word)

theorem entries_routes {real : Type} [Sail.SailReal real] (pc : Int) (word : BitVec 32) :
    (entries (real := real) pc word).map Arm.route = routes := by
  rfl

theorem exactSegment {real : Type} [Sail.SailReal real] (pc : Int) (word : BitVec 32) :
    __DecodeA64_SVE__seg1 (real := real) pc word = runSegment word (entries (real :=
        real) pc word) := by
  unfold __DecodeA64_SVE__seg1 entries routes actions
  simp (config := {decide := true}) only [List.zipWith, runSegment, fld, Guard.test,
    Sail.BitVec.extractLsb, BitVec.extractLsb, Sail.BitVec.castWidth_eq, Nat.reduceSub,
        Nat.reduceAdd,
    singletonSlice, BitVec.extractLsb'_eq_self, Bool.and_assoc, Bool.or_assoc] <;> rfl

end IsaWitness.ModelIface.Decode.Groups.SVE.S01
