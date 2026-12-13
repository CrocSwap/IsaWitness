/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.SimdRouting

@[expose] public section

/-! Scratch probe: DataProcReg segment - as a route table (D776). -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode.SimdRouting
set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.Groups.DataProcReg.Whole

def routes : List Route :=
  [
    ⟨.slice 10 21 1486856#21, 1⟩,
    ⟨.both (.slice 21 10 208#10) (.slice 10 6 0#6), 6⟩,
    ⟨.both (.slice 21 10 464#10) (.slice 10 6 0#6), 7⟩,
    ⟨.both (.slice 21 10 720#10) (.slice 10 6 0#6), 8⟩,
    ⟨.both (.slice 21 10 976#10) (.slice 10 6 0#6), 9⟩,
    ⟨.both (.slice 24 7 11#7) (.slice 21 1 0#1), 14⟩,
    ⟨.both (.slice 24 7 43#7) (.slice 21 1 0#1), 15⟩,
    ⟨.both (.slice 24 7 75#7) (.slice 21 1 0#1), 16⟩,
    ⟨.both (.slice 24 7 107#7) (.slice 21 1 0#1), 17⟩,
    ⟨.slice 21 10 89#10, 22⟩,
    ⟨.slice 21 10 345#10, 23⟩,
    ⟨.slice 21 10 601#10, 24⟩,
    ⟨.slice 21 10 857#10, 25⟩,
    ⟨.both (.slice 24 7 10#7) (.slice 21 1 0#1), 48⟩,
    ⟨.both (.slice 24 7 106#7) (.slice 21 1 0#1), 49⟩,
    ⟨.both (.slice 24 7 10#7) (.slice 21 1 1#1), 50⟩,
    ⟨.both (.slice 24 7 106#7) (.slice 21 1 1#1), 51⟩,
    ⟨.both (.slice 24 7 74#7) (.slice 21 1 1#1), 52⟩,
    ⟨.both (.slice 24 7 74#7) (.slice 21 1 0#1), 53⟩,
    ⟨.both (.slice 24 7 42#7) (.slice 21 1 1#1), 54⟩,
    ⟨.both (.slice 24 7 42#7) (.slice 21 1 0#1), 55⟩,
    ⟨.both (.slice 21 10 214#10) (.slice 10 6 10#6), 56⟩,
    ⟨.both (.slice 21 10 214#10) (.slice 10 6 8#6), 57⟩,
    ⟨.both (.slice 21 10 214#10) (.slice 10 6 9#6), 58⟩,
    ⟨.both (.slice 21 10 214#10) (.slice 10 6 11#6), 59⟩,
    ⟨.both (.slice 14 18 224004#18) (.slice 10 3 6#3), 60⟩,
    ⟨.both (.slice 14 18 224004#18) (.slice 10 3 7#3), 61⟩,
    ⟨.both (.slice 14 18 224004#18) (.slice 10 3 4#3), 62⟩,
    ⟨.both (.slice 14 18 224004#18) (.slice 10 3 5#3), 64⟩,
    ⟨.both (.slice 21 10 466#10) (.both (.slice 10 2 0#2) (.slice 4 1 0#1)), 119⟩,
    ⟨.both (.slice 21 10 978#10) (.both (.slice 10 2 0#2) (.slice 4 1 0#1)), 120⟩,
    ⟨.both (.slice 21 10 466#10) (.both (.slice 10 2 2#2) (.slice 4 1 0#1)), 121⟩,
    ⟨.both (.slice 21 10 978#10) (.both (.slice 10 2 2#2) (.slice 4 1 0#1)), 122⟩,
    ⟨.slice 10 21 1486853#21, 127⟩,
    ⟨.slice 10 21 1486852#21, 128⟩,
    ⟨.slice 10 21 1486855#21, 151⟩,
    ⟨.both (.slice 21 10 214#10) (.slice 12 4 4#4), 185⟩,
    ⟨.both (.slice 21 10 214#10) (.slice 12 4 5#4), 186⟩,
    ⟨.both (.slice 21 10 212#10) (.slice 10 2 0#2), 187⟩,
    ⟨.both (.slice 21 10 212#10) (.slice 10 2 1#2), 188⟩,
    ⟨.both (.slice 21 10 724#10) (.slice 10 2 0#2), 189⟩,
    ⟨.both (.slice 21 10 724#10) (.slice 10 2 1#2), 190⟩,
    ⟨.slice 10 21 1486854#21, 191⟩,
    ⟨.both (.slice 21 11 1238#11) (.slice 10 6 5#6), 477⟩,
    ⟨.both (.slice 21 11 1238#11) (.slice 10 6 4#6), 482⟩,
    ⟨.both (.slice 21 10 216#10) (.slice 15 1 0#1), 690⟩,
    ⟨.both (.slice 21 10 216#10) (.slice 15 1 1#1), 691⟩,
    ⟨.both (.slice 14 18 224004#18) (.slice 10 3 2#3), 708⟩,
    ⟨.both (.slice 14 18 224004#18) (.slice 10 3 3#3), 709⟩,
    ⟨.both (.slice 21 11 1238#11) (.slice 10 6 12#6), 710⟩,
    ⟨.both (.slice 14 18 224004#18) (.slice 10 3 0#3), 711⟩,
    ⟨.both (.slice 14 18 224004#18) (.slice 10 3 1#3), 713⟩,
    ⟨.slice 10 21 1486848#21, 719⟩,
    ⟨.slice 11 20 743425#20, 736⟩,
    ⟨.slice 10 21 1486849#21, 737⟩,
    ⟨.slice 10 22 3584002#22, 738⟩,
    ⟨.both (.slice 21 11 1488#11) (.both (.slice 10 5 1#5) (.slice 4 1 0#1)), 742⟩,
    ⟨.both (.slice 21 10 214#10) (.slice 10 6 3#6), 781⟩,
    ⟨.both (.slice 21 10 214#10) (.slice 10 6 2#6), 782⟩,
    ⟨.both (.slice 15 17 29696#17) (.both (.slice 10 4 2#4) (.slice 0 5 13#5)), 791⟩,
    ⟨.both (.slice 21 11 1241#11) (.slice 15 1 0#1), 828⟩,
    ⟨.both (.slice 21 11 1241#11) (.slice 15 1 1#1), 829⟩,
    ⟨.both (.slice 21 11 1245#11) (.slice 15 1 0#1), 830⟩,
    ⟨.both (.slice 21 11 1245#11) (.slice 15 1 1#1), 831⟩,
    ⟨.both (.slice 21 10 214#10) (.slice 10 6 24#6), 833⟩,
    ⟨.both (.slice 21 10 214#10) (.slice 10 6 26#6), 848⟩,
    ⟨.both (.slice 21 11 1242#11) (.slice 10 6 31#6), 861⟩,
    ⟨.both (.slice 21 11 1246#11) (.slice 10 6 31#6), 862⟩,
    ⟨.both (.slice 21 11 1238#11) (.slice 10 6 0#6), 991⟩,
    ⟨.both (.slice 21 11 1494#11) (.slice 10 6 0#6), 992⟩,
    ⟨.both (.slice 21 10 214#10) (.slice 10 6 25#6), 1019⟩,
    ⟨.both (.slice 21 10 214#10) (.slice 10 6 27#6), 1020⟩,
    ⟨.both (.slice 11 21 1792040#21) (.slice 5 5 31#5), 1032⟩
  ]

noncomputable def actions {real : Type} [Sail.SailReal real] (pc : Int) (w : BitVec
    32) : List (SailM Unit) :=
  [
    (decode_abs_aarch64_instrs_integer_arithmetic_unary_abs (fld w 0 5) (fld w 5 5) (fld w 31 1)),
    (decode_adc_aarch64_instrs_integer_arithmetic_add_sub_carry (fld w 0 5) (fld w 5 5) (fld w 16
        5) (fld w 29 1) (fld w 30 1) (fld w 31 1)),
    (decode_adcs_aarch64_instrs_integer_arithmetic_add_sub_carry (fld w 0 5) (fld w 5 5) (fld w 16
        5) (fld w 29 1) (fld w 30 1) (fld w 31 1)),
    (decode_sbc_aarch64_instrs_integer_arithmetic_add_sub_carry (fld w 0 5) (fld w 5 5) (fld w 16
        5) (fld w 29 1) (fld w 30 1) (fld w 31 1)),
    (decode_sbcs_aarch64_instrs_integer_arithmetic_add_sub_carry (fld w 0 5) (fld w 5 5) (fld w 16
        5) (fld w 29 1) (fld w 30 1) (fld w 31 1)),
    (decode_add_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg (fld w 0 5) (fld w
        5 5) (fld w 10 6) (fld w 16 5) (fld w 22 2) (fld w 29 1) (fld w 30 1) (fld w 31 1)),
    (decode_adds_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg (fld w 0 5) (fld
        w 5 5) (fld w 10 6) (fld w 16 5) (fld w 22 2) (fld w 29 1) (fld w 30 1) (fld w 31 1)),
    (decode_sub_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg (fld w 0 5) (fld w
        5 5) (fld w 10 6) (fld w 16 5) (fld w 22 2) (fld w 29 1) (fld w 30 1) (fld w 31 1)),
    (decode_subs_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg (fld w 0 5) (fld
        w 5 5) (fld w 10 6) (fld w 16 5) (fld w 22 2) (fld w 29 1) (fld w 30 1) (fld w 31 1)),
    (decode_add_addsub_ext_aarch64_instrs_integer_arithmetic_add_sub_extendedreg (fld w 0 5) (fld w
        5 5) (fld w 10 3) (fld w 13 3) (fld w 16 5) (fld w 29 1) (fld w 30 1) (fld w 31 1)),
    (decode_adds_addsub_ext_aarch64_instrs_integer_arithmetic_add_sub_extendedreg (fld w 0 5) (fld w
        5 5) (fld w 10 3) (fld w 13 3) (fld w 16 5) (fld w 29 1) (fld w 30 1) (fld w 31 1)),
    (decode_sub_addsub_ext_aarch64_instrs_integer_arithmetic_add_sub_extendedreg (fld w 0 5) (fld w
        5 5) (fld w 10 3) (fld w 13 3) (fld w 16 5) (fld w 29 1) (fld w 30 1) (fld w 31 1)),
    (decode_subs_addsub_ext_aarch64_instrs_integer_arithmetic_add_sub_extendedreg (fld w 0 5) (fld w
        5 5) (fld w 10 3) (fld w 13 3) (fld w 16 5) (fld w 29 1) (fld w 30 1) (fld w 31 1)),
    (decode_and_log_shift_aarch64_instrs_integer_logical_shiftedreg (fld w 0 5) (fld w 5 5) (fld w
        10 6) (fld w 16 5) (fld w 21 1) (fld w 22 2) (fld w 29 2) (fld w 31 1)),
    (decode_ands_log_shift_aarch64_instrs_integer_logical_shiftedreg (fld w 0 5) (fld w 5 5) (fld w
        10 6) (fld w 16 5) (fld w 21 1) (fld w 22 2) (fld w 29 2) (fld w 31 1)),
    (decode_bic_log_shift_aarch64_instrs_integer_logical_shiftedreg (fld w 0 5) (fld w 5 5) (fld w
        10 6) (fld w 16 5) (fld w 21 1) (fld w 22 2) (fld w 29 2) (fld w 31 1)),
    (decode_bics_aarch64_instrs_integer_logical_shiftedreg (fld w 0 5) (fld w 5 5) (fld w 10 6) (fld
        w 16 5) (fld w 21 1) (fld w 22 2) (fld w 29 2) (fld w 31 1)),
    (decode_eon_aarch64_instrs_integer_logical_shiftedreg (fld w 0 5) (fld w 5 5) (fld w 10 6) (fld
        w 16 5) (fld w 21 1) (fld w 22 2) (fld w 29 2) (fld w 31 1)),
    (decode_eor_log_shift_aarch64_instrs_integer_logical_shiftedreg (fld w 0 5) (fld w 5 5) (fld w
        10 6) (fld w 16 5) (fld w 21 1) (fld w 22 2) (fld w 29 2) (fld w 31 1)),
    (decode_orn_log_shift_aarch64_instrs_integer_logical_shiftedreg (fld w 0 5) (fld w 5 5) (fld w
        10 6) (fld w 16 5) (fld w 21 1) (fld w 22 2) (fld w 29 2) (fld w 31 1)),
    (decode_orr_log_shift_aarch64_instrs_integer_logical_shiftedreg (fld w 0 5) (fld w 5 5) (fld w
        10 6) (fld w 16 5) (fld w 21 1) (fld w 22 2) (fld w 29 2) (fld w 31 1)),
    (decode_asrv_aarch64_instrs_integer_shift_variable (fld w 0 5) (fld w 5 5) (fld w 10 2) (fld w
        16 5) (fld w 31 1)),
    (decode_lslv_aarch64_instrs_integer_shift_variable (fld w 0 5) (fld w 5 5) (fld w 10 2) (fld w
        16 5) (fld w 31 1)),
    (decode_lsrv_aarch64_instrs_integer_shift_variable (fld w 0 5) (fld w 5 5) (fld w 10 2) (fld w
        16 5) (fld w 31 1)),
    (decode_rorv_aarch64_instrs_integer_shift_variable (fld w 0 5) (fld w 5 5) (fld w 10 2) (fld w
        16 5) (fld w 31 1)),
    (decode_autda_aarch64_instrs_integer_pac_autda_dp_1src (fld w 0 5) (fld w 5 5) (fld w 13 1)),
    (decode_autdb_aarch64_instrs_integer_pac_autdb_dp_1src (fld w 0 5) (fld w 5 5) (fld w 13 1)),
    (decode_autia_aarch64_instrs_integer_pac_autia_dp_1src (fld w 0 5) (fld w 5 5) (fld w 13 1)),
    (decode_autib_aarch64_instrs_integer_pac_autib_dp_1src (fld w 0 5) (fld w 5 5) (fld w 13 1)),
    (decode_ccmn_reg_aarch64_instrs_integer_conditional_compare_register (fld w 0 4) (fld w 5
        5) (fld w 12 4) (fld w 16 5) (fld w 30 1) (fld w 31 1)),
    (decode_ccmp_reg_aarch64_instrs_integer_conditional_compare_register (fld w 0 4) (fld w 5
        5) (fld w 12 4) (fld w 16 5) (fld w 30 1) (fld w 31 1)),
    (decode_ccmn_imm_aarch64_instrs_integer_conditional_compare_immediate (fld w 0 4) (fld w 5
        5) (fld w 12 4) (fld w 16 5) (fld w 30 1) (fld w 31 1)),
    (decode_ccmp_imm_aarch64_instrs_integer_conditional_compare_immediate (fld w 0 4) (fld w 5
        5) (fld w 12 4) (fld w 16 5) (fld w 30 1) (fld w 31 1)),
    (decode_cls_int_aarch64_instrs_integer_arithmetic_cnt (fld w 0 5) (fld w 5 5) (fld w 10 1) (fld
        w 31 1)),
    (decode_clz_int_aarch64_instrs_integer_arithmetic_cnt (fld w 0 5) (fld w 5 5) (fld w 10 1) (fld
        w 31 1)),
    (decode_cnt_aarch64_instrs_integer_arithmetic_unary_cnt (fld w 0 5) (fld w 5 5) (fld w 31 1)),
    (decode_crc32_aarch64_instrs_integer_crc (fld w 0 5) (fld w 5 5) (fld w 10 2) (fld w 12 1) (fld
        w 16 5) (fld w 31 1)),
    (decode_crc32c_aarch64_instrs_integer_crc (fld w 0 5) (fld w 5 5) (fld w 10 2) (fld w 12 1) (fld
        w 16 5) (fld w 31 1)),
    (decode_csel_aarch64_instrs_integer_conditional_select (fld w 0 5) (fld w 5 5) (fld w 10 1) (fld
        w 12 4) (fld w 16 5) (fld w 30 1) (fld w 31 1)),
    (decode_csinc_aarch64_instrs_integer_conditional_select (fld w 0 5) (fld w 5 5) (fld w 10
        1) (fld w 12 4) (fld w 16 5) (fld w 30 1) (fld w 31 1)),
    (decode_csinv_aarch64_instrs_integer_conditional_select (fld w 0 5) (fld w 5 5) (fld w 10
        1) (fld w 12 4) (fld w 16 5) (fld w 30 1) (fld w 31 1)),
    (decode_csneg_aarch64_instrs_integer_conditional_select (fld w 0 5) (fld w 5 5) (fld w 10
        1) (fld w 12 4) (fld w 16 5) (fld w 30 1) (fld w 31 1)),
    (decode_ctz_aarch64_instrs_integer_arithmetic_unary_ctz (fld w 0 5) (fld w 5 5) (fld w 31 1)),
    (decode_gmi_aarch64_instrs_integer_tags_mcinserttagmask (fld w 0 5) (fld w 5 5) (fld w 16 5)),
    (decode_irg_aarch64_instrs_integer_tags_mcinsertrandomtag (fld w 0 5) (fld w 5 5) (fld w 16 5)),
    (decode_madd_aarch64_instrs_integer_arithmetic_mul_uniform_add_sub (fld w 0 5) (fld w 5 5) (fld
        w 10 5) (fld w 15 1) (fld w 16 5) (fld w 31 1)),
    (decode_msub_aarch64_instrs_integer_arithmetic_mul_uniform_add_sub (fld w 0 5) (fld w 5 5) (fld
        w 10 5) (fld w 15 1) (fld w 16 5) (fld w 31 1)),
    (decode_pacda_aarch64_instrs_integer_pac_pacda_dp_1src (fld w 0 5) (fld w 5 5) (fld w 13 1)),
    (decode_pacdb_aarch64_instrs_integer_pac_pacdb_dp_1src (fld w 0 5) (fld w 5 5) (fld w 13 1)),
    (decode_pacga_aarch64_instrs_integer_pac_pacga_dp_2src (fld w 0 5) (fld w 5 5) (fld w 16 5)),
    (decode_pacia_aarch64_instrs_integer_pac_pacia_dp_1src (fld w 0 5) (fld w 5 5) (fld w 13 1)),
    (decode_pacib_aarch64_instrs_integer_pac_pacib_dp_1src (fld w 0 5) (fld w 5 5) (fld w 13 1)),
    (decode_rbit_int_aarch64_instrs_integer_arithmetic_rbit (fld w 0 5) (fld w 5 5) (fld w 31 1)),
    (decode_rev_aarch64_instrs_integer_arithmetic_rev (fld w 0 5) (fld w 5 5) (fld w 10 2) (fld w 31
        1)),
    (decode_rev16_int_aarch64_instrs_integer_arithmetic_rev (fld w 0 5) (fld w 5 5) (fld w 10
        2) (fld w 31 1)),
    (decode_rev32_int_aarch64_instrs_integer_arithmetic_rev (fld w 0 5) (fld w 5 5) (fld w 10
        2) (fld w 31 1)),
    (decode_rmif_aarch64_instrs_integer_flags_rmif (fld w 0 4) (fld w 5 5) (fld w 15 6) (fld w 31
        1)),
    (decode_sdiv_aarch64_instrs_integer_arithmetic_div (fld w 0 5) (fld w 5 5) (fld w 10 1) (fld w
        16 5) (fld w 31 1)),
    (decode_udiv_aarch64_instrs_integer_arithmetic_div (fld w 0 5) (fld w 5 5) (fld w 10 1) (fld w
        16 5) (fld w 31 1)),
    (decode_setf_aarch64_instrs_integer_flags_setf (fld w 5 5) (fld w 14 1) (fld w 31 1)),
    (decode_smaddl_aarch64_instrs_integer_arithmetic_mul_widening_32_64 (fld w 0 5) (fld w 5 5) (fld
        w 10 5) (fld w 15 1) (fld w 16 5) (fld w 23 1)),
    (decode_smsubl_aarch64_instrs_integer_arithmetic_mul_widening_32_64 (fld w 0 5) (fld w 5 5) (fld
        w 10 5) (fld w 15 1) (fld w 16 5) (fld w 23 1)),
    (decode_umaddl_aarch64_instrs_integer_arithmetic_mul_widening_32_64 (fld w 0 5) (fld w 5 5) (fld
        w 10 5) (fld w 15 1) (fld w 16 5) (fld w 23 1)),
    (decode_umsubl_aarch64_instrs_integer_arithmetic_mul_widening_32_64 (fld w 0 5) (fld w 5 5) (fld
        w 10 5) (fld w 15 1) (fld w 16 5) (fld w 23 1)),
    (decode_smax_reg_aarch64_instrs_integer_arithmetic_max_min_smax_reg (fld w 0 5) (fld w 5 5) (fld
        w 16 5) (fld w 31 1)),
    (decode_smin_reg_aarch64_instrs_integer_arithmetic_max_min_smin_reg (fld w 0 5) (fld w 5 5) (fld
        w 16 5) (fld w 31 1)),
    if (((((((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access w
        10)])) != 1#1) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access w
        11)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access w
        12)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access w
        13)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access w
        14)])) != 1#1)) : Bool) then sailThrow ((.Error_ConstrainedUnpredictable
        ())) else (do (decode_smulh_aarch64_instrs_integer_arithmetic_mul_widening_64_128hi (fld w 0
        5) (fld w 5 5) (fld w 10 5) (fld w 16 5) (fld w 23 1))),
    if (((((((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access w
        10)])) != 1#1) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access w
        11)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access w
        12)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access w
        13)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access w
        14)])) != 1#1)) : Bool) then sailThrow ((.Error_ConstrainedUnpredictable
        ())) else (do (decode_umulh_aarch64_instrs_integer_arithmetic_mul_widening_64_128hi (fld w 0
        5) (fld w 5 5) (fld w 10 5) (fld w 16 5) (fld w 23 1))),
    (decode_subp_aarch64_instrs_integer_arithmetic_pointer_mcsubtracttaggedaddress (fld w 0 5) (fld
        w 5 5) (fld w 16 5)),
    (decode_subps_aarch64_instrs_integer_arithmetic_pointer_mcsubtracttaggedaddresssetflags (fld w 0
        5) (fld w 5 5) (fld w 16 5)),
    (decode_umax_reg_aarch64_instrs_integer_arithmetic_max_min_umax_reg (fld w 0 5) (fld w 5 5) (fld
        w 16 5) (fld w 31 1)),
    (decode_umin_reg_aarch64_instrs_integer_arithmetic_max_min_umin_reg (fld w 0 5) (fld w 5 5) (fld
        w 16 5) (fld w 31 1)),
    (decode_xpac_aarch64_instrs_integer_pac_strip_dp_1src (fld w 0 5) (fld w 5 5) (fld w 10 1))
  ]

noncomputable def entries {real : Type} [Sail.SailReal real] (pc : Int) (word : BitVec
    32) : List Arm :=
  routes.zipWith (fun r a => ⟨r, a⟩) (actions (real := real) pc word)

theorem entries_routes {real : Type} [Sail.SailReal real] (pc : Int) (word : BitVec 32) :
    (entries (real := real) pc word).map Arm.route = routes := by
  rfl

theorem exactSegment {real : Type} [Sail.SailReal real] (pc : Int) (word : BitVec 32) :
    __DecodeA64_DataProcReg (real := real) pc word = runTerminal word (entries (real :=
        real) pc word) := by
  unfold __DecodeA64_DataProcReg entries routes actions
  simp (config := {decide := true}) only [List.zipWith, runTerminal, terminalFallback, fld,
      Guard.test,
    Sail.BitVec.extractLsb, BitVec.extractLsb, Sail.BitVec.castWidth_eq, Nat.reduceSub,
        Nat.reduceAdd,
    singletonSlice, BitVec.extractLsb'_eq_self, Bool.and_assoc, Bool.or_assoc] <;> rfl

end IsaWitness.ModelIface.Decode.Groups.DataProcReg.Whole
