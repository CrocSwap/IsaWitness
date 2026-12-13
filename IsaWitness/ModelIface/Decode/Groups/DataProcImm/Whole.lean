/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.SimdRouting

@[expose] public section

/-! Scratch probe: DataProcImm segment - as a route table (D776). -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode.SimdRouting
set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.Groups.DataProcImm.Whole

def routes : List Route :=
  [
    ⟨.slice 23 8 34#8, 18⟩,
    ⟨.slice 23 8 98#8, 19⟩,
    ⟨.slice 23 8 162#8, 20⟩,
    ⟨.slice 23 8 226#8, 21⟩,
    ⟨.both (.slice 22 10 582#10) (.slice 14 2 0#2), 26⟩,
    ⟨.both (.slice 31 1 0#1) (.slice 24 5 16#5), 34⟩,
    ⟨.both (.slice 31 1 1#1) (.slice 24 5 16#5), 35⟩,
    ⟨.slice 23 8 36#8, 40⟩,
    ⟨.slice 23 8 228#8, 41⟩,
    ⟨.slice 23 8 164#8, 42⟩,
    ⟨.slice 23 8 100#8, 43⟩,
    ⟨.slice 23 8 102#8, 76⟩,
    ⟨.slice 23 8 38#8, 77⟩,
    ⟨.slice 23 8 166#8, 78⟩,
    ⟨.both (.slice 23 8 39#8) (.slice 21 1 0#1), 206⟩,
    ⟨.slice 23 8 229#8, 696⟩,
    ⟨.slice 23 8 37#8, 697⟩,
    ⟨.slice 23 8 165#8, 698⟩,
    ⟨.slice 18 13 1136#13, 832⟩,
    ⟨.slice 18 13 1138#13, 847⟩,
    ⟨.both (.slice 22 10 838#10) (.slice 14 2 0#2), 990⟩,
    ⟨.slice 18 13 1137#13, 1018⟩,
    ⟨.slice 18 13 1139#13, 1021⟩
  ]

noncomputable def actions (pc : Int) (w : BitVec 32) : List (SailM Unit) :=
  [
    (decode_add_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate (fld w 0 5) (fld w 5
        5) (fld w 10 12) (fld w 22 1) (fld w 29 1) (fld w 30 1) (fld w 31 1)),
    (decode_adds_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate (fld w 0 5) (fld w 5
        5) (fld w 10 12) (fld w 22 1) (fld w 29 1) (fld w 30 1) (fld w 31 1)),
    (decode_sub_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate (fld w 0 5) (fld w 5
        5) (fld w 10 12) (fld w 22 1) (fld w 29 1) (fld w 30 1) (fld w 31 1)),
    (decode_subs_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate (fld w 0 5) (fld w 5
        5) (fld w 10 12) (fld w 22 1) (fld w 29 1) (fld w 30 1) (fld w 31 1)),
    if ((((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access w
        14)])) != 0#1) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access w
        15)])) != 0#1)) : Bool) then sailThrow ((.Error_ConstrainedUnpredictable
        ())) else (do (decode_addg_aarch64_instrs_integer_tags_mcaddtag (fld w 0 5) (fld w 5 5) (fld
        w 10 4) (fld w 14 2) (fld w 16 6))),
    (decode_adr_aarch64_instrs_integer_arithmetic_address_pc_rel (fld w 0 5) (fld w 5 19) (fld w 29
        2) (fld w 31 1)),
    (decode_adrp_aarch64_instrs_integer_arithmetic_address_pc_rel (fld w 0 5) (fld w 5 19) (fld w 29
        2) (fld w 31 1)),
    (decode_and_log_imm_aarch64_instrs_integer_logical_immediate (fld w 0 5) (fld w 5 5) (fld w 10
        6) (fld w 16 6) (fld w 22 1) (fld w 29 2) (fld w 31 1)),
    (decode_ands_log_imm_aarch64_instrs_integer_logical_immediate (fld w 0 5) (fld w 5 5) (fld w 10
        6) (fld w 16 6) (fld w 22 1) (fld w 29 2) (fld w 31 1)),
    (decode_eor_log_imm_aarch64_instrs_integer_logical_immediate (fld w 0 5) (fld w 5 5) (fld w 10
        6) (fld w 16 6) (fld w 22 1) (fld w 29 2) (fld w 31 1)),
    (decode_orr_log_imm_aarch64_instrs_integer_logical_immediate (fld w 0 5) (fld w 5 5) (fld w 10
        6) (fld w 16 6) (fld w 22 1) (fld w 29 2) (fld w 31 1)),
    (decode_bfm_aarch64_instrs_integer_bitfield (fld w 0 5) (fld w 5 5) (fld w 10 6) (fld w 16
        6) (fld w 22 1) (fld w 29 2) (fld w 31 1)),
    (decode_sbfm_aarch64_instrs_integer_bitfield (fld w 0 5) (fld w 5 5) (fld w 10 6) (fld w 16
        6) (fld w 22 1) (fld w 29 2) (fld w 31 1)),
    (decode_ubfm_aarch64_instrs_integer_bitfield (fld w 0 5) (fld w 5 5) (fld w 10 6) (fld w 16
        6) (fld w 22 1) (fld w 29 2) (fld w 31 1)),
    (decode_extr_aarch64_instrs_integer_ins_ext_extract_immediate (fld w 0 5) (fld w 5 5) (fld w 10
        6) (fld w 16 5) (fld w 22 1) (fld w 31 1)),
    (decode_movk_aarch64_instrs_integer_ins_ext_insert_movewide (fld w 0 5) (fld w 5 16) (fld w 21
        2) (fld w 29 2) (fld w 31 1)),
    (decode_movn_aarch64_instrs_integer_ins_ext_insert_movewide (fld w 0 5) (fld w 5 16) (fld w 21
        2) (fld w 29 2) (fld w 31 1)),
    (decode_movz_aarch64_instrs_integer_ins_ext_insert_movewide (fld w 0 5) (fld w 5 16) (fld w 21
        2) (fld w 29 2) (fld w 31 1)),
    (decode_smax_imm_aarch64_instrs_integer_arithmetic_max_min_smax_imm (fld w 0 5) (fld w 5 5) (fld
        w 10 8) (fld w 31 1)),
    (decode_smin_imm_aarch64_instrs_integer_arithmetic_max_min_smin_imm (fld w 0 5) (fld w 5 5) (fld
        w 10 8) (fld w 31 1)),
    if ((((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access w
        14)])) != 0#1) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access w
        15)])) != 0#1)) : Bool) then sailThrow ((.Error_ConstrainedUnpredictable
        ())) else (do (decode_subg_aarch64_instrs_integer_tags_mcsubtag (fld w 0 5) (fld w 5 5) (fld
        w 10 4) (fld w 14 2) (fld w 16 6))),
    (decode_umax_imm_aarch64_instrs_integer_arithmetic_max_min_umax_imm (fld w 0 5) (fld w 5 5) (fld
        w 10 8) (fld w 31 1)),
    (decode_umin_imm_aarch64_instrs_integer_arithmetic_max_min_umin_imm (fld w 0 5) (fld w 5 5) (fld
        w 10 8) (fld w 31 1))
  ]

noncomputable def entries (pc : Int) (word : BitVec 32) : List Arm :=
  routes.zipWith (fun r a => ⟨r, a⟩) (actions pc word)

theorem entries_routes (pc : Int) (word : BitVec 32) :
    (entries pc word).map Arm.route = routes := by
  rfl

theorem exactSegment (pc : Int) (word : BitVec 32) :
    __DecodeA64_DataProcImm pc word = runTerminal word (entries pc word) := by
  unfold __DecodeA64_DataProcImm entries routes actions
  simp (config := {decide := true}) only [List.zipWith, runTerminal, terminalFallback, fld,
      Guard.test,
    Sail.BitVec.extractLsb, BitVec.extractLsb, Sail.BitVec.castWidth_eq, Nat.reduceSub,
        Nat.reduceAdd,
    singletonSlice, BitVec.extractLsb'_eq_self, Bool.and_assoc, Bool.or_assoc] <;> rfl

end IsaWitness.ModelIface.Decode.Groups.DataProcImm.Whole
