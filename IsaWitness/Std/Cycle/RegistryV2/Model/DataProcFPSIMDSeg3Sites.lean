/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Site
public import ArmFull.Fn.M1329

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.exception

def dataProcFPSIMDSeg3Sites (real : Type) [SailReal real] (__opcode : BitVec 32) : List (Site Bool) := [
    ⟨((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b0111111011111000110010#22 : (BitVec 22))) : Bool) : Bool), 254, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let op := (BitVec.slice __opcode 12 1)
        let U := (BitVec.slice __opcode 29 1)
        (decode_fcmge_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_fp16_bulk_sisd (real := real) Rd Rn op
          U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b011111101#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0x832#12 : (BitVec 12)))) : Bool) : Bool), 255, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let op := (BitVec.slice __opcode 12 1)
        let sz := (BitVec.slice __opcode 22 1)
        let U := (BitVec.slice __opcode 29 1)
        (decode_fcmge_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_float_bulk_sisd (real := real) Rd
          Rn op sz U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 20) (Sail.BitVec.extractLsb __opcode 29 10)) == (0xBBE32#20 : (BitVec 20)))) : Bool) : Bool), 256, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let op := (BitVec.slice __opcode 12 1)
        let U := (BitVec.slice __opcode 29 1)
        let Q := (BitVec.slice __opcode 30 1)
        (decode_fcmge_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_fp16_bulk_simd (real := real)
          Rd Rn op U Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 29 23)) == (0b1011101#7 : (BitVec 7))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0x832#12 : (BitVec 12))))) : Bool) : Bool), 257, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let op := (BitVec.slice __opcode 12 1)
        let sz := (BitVec.slice __opcode 22 1)
        let U := (BitVec.slice __opcode 29 1)
        let Q := (BitVec.slice __opcode 30 1)
        (decode_fcmge_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_float_bulk_simd (real := real)
          Rd Rn op sz U Q)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b0101111011111000110010#22 : (BitVec 22))) : Bool) : Bool), 258, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let op := (BitVec.slice __opcode 12 1)
        let U := (BitVec.slice __opcode 29 1)
        (decode_fcmgt_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_fp16_bulk_sisd (real := real)
          Rd Rn op U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b010111101#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0x832#12 : (BitVec 12)))) : Bool) : Bool), 259, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let op := (BitVec.slice __opcode 12 1)
        let sz := (BitVec.slice __opcode 22 1)
        let U := (BitVec.slice __opcode 29 1)
        (decode_fcmgt_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_float_bulk_sisd (real := real)
          Rd Rn op sz U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 20) (Sail.BitVec.extractLsb __opcode 29 10)) == (0x3BE32#20 : (BitVec 20)))) : Bool) : Bool), 260, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let op := (BitVec.slice __opcode 12 1)
        let U := (BitVec.slice __opcode 29 1)
        let Q := (BitVec.slice __opcode 30 1)
        (decode_fcmgt_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_fp16_bulk_simd (real := real)
          Rd Rn op U Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 29 23)) == (0b0011101#7 : (BitVec 7))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0x832#12 : (BitVec 12))))) : Bool) : Bool), 261, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let op := (BitVec.slice __opcode 12 1)
        let sz := (BitVec.slice __opcode 22 1)
        let U := (BitVec.slice __opcode 29 1)
        let Q := (BitVec.slice __opcode 30 1)
        (decode_fcmgt_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_float_bulk_simd (real := real)
          Rd Rn op sz U Q)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b0111111011111000110110#22 : (BitVec 22))) : Bool) : Bool), 262, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let op := (BitVec.slice __opcode 12 1)
        let U := (BitVec.slice __opcode 29 1)
        (decode_fcmle_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_fp16_bulk_sisd (real := real)
          Rd Rn op U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b011111101#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0x836#12 : (BitVec 12)))) : Bool) : Bool), 263, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let op := (BitVec.slice __opcode 12 1)
        let sz := (BitVec.slice __opcode 22 1)
        let U := (BitVec.slice __opcode 29 1)
        (decode_fcmle_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_float_bulk_sisd (real := real)
          Rd Rn op sz U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 20) (Sail.BitVec.extractLsb __opcode 29 10)) == (0xBBE36#20 : (BitVec 20)))) : Bool) : Bool), 264, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let op := (BitVec.slice __opcode 12 1)
        let U := (BitVec.slice __opcode 29 1)
        let Q := (BitVec.slice __opcode 30 1)
        (decode_fcmle_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_fp16_bulk_simd (real := real)
          Rd Rn op U Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 29 23)) == (0b1011101#7 : (BitVec 7))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0x836#12 : (BitVec 12))))) : Bool) : Bool), 265, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let op := (BitVec.slice __opcode 12 1)
        let sz := (BitVec.slice __opcode 22 1)
        let U := (BitVec.slice __opcode 29 1)
        let Q := (BitVec.slice __opcode 30 1)
        (decode_fcmle_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_float_bulk_simd (real := real)
          Rd Rn op sz U Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b101110#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b110#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 10 10)) == (1#1 : (BitVec 1))))))) : Bool) : Bool), 266, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let rot := (BitVec.slice __opcode 11 2)
        let Rm := (BitVec.slice __opcode 16 5)
        let size := (BitVec.slice __opcode 22 2)
        let Q := (BitVec.slice __opcode 30 1)
        (decode_fcmla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_fp_complex (real := real)
          Rd Rn rot Rm size Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b101111#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 12 12)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 10 10)) == (0#1 : (BitVec 1))))))) : Bool) : Bool), 267, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let H := (BitVec.slice __opcode 11 1)
        let rot := (BitVec.slice __opcode 13 2)
        let Rm := (BitVec.slice __opcode 16 4)
        let M := (BitVec.slice __opcode 20 1)
        let L := (BitVec.slice __opcode 21 1)
        let size := (BitVec.slice __opcode 22 2)
        let Q := (BitVec.slice __opcode 30 1)
        (decode_fcmla_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_complex (real := real)
          Rd Rn H rot Rm M L size Q)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b0101111011111000111010#22 : (BitVec 22))) : Bool) : Bool), 268, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        (decode_fcmlt_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_fp16_lessthan_sisd (real := real)
          Rd Rn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b010111101#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0x83A#12 : (BitVec 12)))) : Bool) : Bool), 269, (do
        let Rd :=
          (BitVec.slice __opcode 0 5)
        let Rn :=
          (BitVec.slice __opcode 5 5)
        let sz :=
          (BitVec.slice __opcode 22 1)
        (decode_fcmlt_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_float_lessthan_sisd (real := real)
          Rd Rn sz)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 20) (Sail.BitVec.extractLsb __opcode 29 10)) == (0x3BE3A#20 : (BitVec 20)))) : Bool) : Bool), 270, (do
        let Rd :=
          (BitVec.slice __opcode 0 5)
        let Rn :=
          (BitVec.slice __opcode 5 5)
        let Q :=
          (BitVec.slice __opcode 30 1)
        (decode_fcmlt_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_fp16_lessthan_simd (real := real)
          Rd Rn Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 29 23)) == (0b0011101#7 : (BitVec 7))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0x83A#12 : (BitVec 12))))) : Bool) : Bool), 271, (do
        let Rd :=
          (BitVec.slice __opcode 0
            5)
        let Rn :=
          (BitVec.slice __opcode 5
            5)
        let sz :=
          (BitVec.slice __opcode
            22 1)
        let Q :=
          (BitVec.slice __opcode
            30 1)
        (decode_fcmlt_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_float_lessthan_simd (real := real)
          Rd Rn sz Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x1E#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001000#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 2 0)) == (0b000#3 : (BitVec 3))))))) : Bool) : Bool), 272, (do
        let opc :=
          (BitVec.slice
            __opcode 3 2)
        let Rn :=
          (BitVec.slice
            __opcode 5 5)
        let Rm :=
          (BitVec.slice
            __opcode 16 5)
        let ftype :=
          (BitVec.slice
            __opcode 22 2)
        (decode_fcmp_float_aarch64_instrs_float_compare_uncond (real := real)
          opc Rn Rm ftype)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x1E#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001000#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 2 0)) == (0b000#3 : (BitVec 3))))))) : Bool) : Bool), 273, (do
        let opc :=
          (BitVec.slice
            __opcode 3 2)
        let Rn :=
          (BitVec.slice
            __opcode 5 5)
        let Rm :=
          (BitVec.slice
            __opcode 16 5)
        let ftype :=
          (BitVec.slice
            __opcode 22 2)
        (decode_fcmpe_float_aarch64_instrs_float_compare_uncond (real := real)
          opc Rn Rm ftype)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x1E#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b11#2 : (BitVec 2))))) : Bool) : Bool), 274, (do
        let Rd :=
          (BitVec.slice
            __opcode 0
            5)
        let Rn :=
          (BitVec.slice
            __opcode 5
            5)
        let cond :=
          (BitVec.slice
            __opcode
            12 4)
        let Rm :=
          (BitVec.slice
            __opcode
            16 5)
        let ftype :=
          (BitVec.slice
            __opcode
            22 2)
        (decode_fcsel_float_aarch64_instrs_float_move_fp_select
          Rd Rn cond
          Rm ftype)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x1E#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 5) (Sail.BitVec.extractLsb __opcode 21 17)) == (0b10001#5 : (BitVec 5))) && ((Sail.BitVec.castWidth (m := 5) (Sail.BitVec.extractLsb __opcode 14 10)) == (0b10000#5 : (BitVec 5))))) : Bool) : Bool), 275, (do
        let Rd :=
          (BitVec.slice
            __opcode
            0 5)
        let Rn :=
          (BitVec.slice
            __opcode
            5 5)
        let opc :=
          (BitVec.slice
            __opcode
            15 2)
        let ftype :=
          (BitVec.slice
            __opcode
            22 2)
        (decode_fcvt_float_aarch64_instrs_float_convert_fp (real := real)
          Rd Rn
          opc
          ftype)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b0101111001111001110010#22 : (BitVec 22))) : Bool) : Bool), 276, (do
        let Rd :=
          (BitVec.slice
            __opcode
            0
            5)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let U :=
          (BitVec.slice
            __opcode
            29
            1)
        (decode_fcvtas_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_tieaway_sisd (real := real)
          Rd
          Rn U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b010111100#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0x872#12 : (BitVec 12)))) : Bool) : Bool), 277, (do
        let Rd :=
          (BitVec.slice
            __opcode
            0
            5)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let sz :=
          (BitVec.slice
            __opcode
            22
            1)
        let U :=
          (BitVec.slice
            __opcode
            29
            1)
        (decode_fcvtas_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_tieaway_sisd (real := real)
          Rd
          Rn
          sz
          U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 20) (Sail.BitVec.extractLsb __opcode 29 10)) == (0x39E72#20 : (BitVec 20)))) : Bool) : Bool), 278, (do
        let Rd :=
          (BitVec.slice
            __opcode
            0
            5)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let U :=
          (BitVec.slice
            __opcode
            29
            1)
        let Q :=
          (BitVec.slice
            __opcode
            30
            1)
        (decode_fcvtas_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_tieaway_simd (real := real)
          Rd
          Rn
          U
          Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 29 23)) == (0b0011100#7 : (BitVec 7))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0x872#12 : (BitVec 12))))) : Bool) : Bool), 279, (do
        let Rd :=
          (BitVec.slice
            __opcode
            0
            5)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let sz :=
          (BitVec.slice
            __opcode
            22
            1)
        let U :=
          (BitVec.slice
            __opcode
            29
            1)
        let Q :=
          (BitVec.slice
            __opcode
            30
            1)
        (decode_fcvtas_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_tieaway_simd (real := real)
          Rd
          Rn
          sz
          U
          Q)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b0111111001111001110010#22 : (BitVec 22))) : Bool) : Bool), 280, (do
        let Rd :=
          (BitVec.slice
            __opcode
            0
            5)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let U :=
          (BitVec.slice
            __opcode
            29
            1)
        (decode_fcvtau_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_tieaway_sisd (real := real)
          Rd
          Rn
          U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b011111100#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0x872#12 : (BitVec 12)))) : Bool) : Bool), 281, (do
        let Rd :=
          (BitVec.slice
            __opcode
            0
            5)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let sz :=
          (BitVec.slice
            __opcode
            22
            1)
        let U :=
          (BitVec.slice
            __opcode
            29
            1)
        (decode_fcvtau_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_tieaway_sisd (real := real)
          Rd
          Rn
          sz
          U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 20) (Sail.BitVec.extractLsb __opcode 29 10)) == (0xB9E72#20 : (BitVec 20)))) : Bool) : Bool), 282, (do
        let Rd :=
          (BitVec.slice
            __opcode
            0
            5)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let U :=
          (BitVec.slice
            __opcode
            29
            1)
        let Q :=
          (BitVec.slice
            __opcode
            30
            1)
        (decode_fcvtau_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_tieaway_simd (real := real)
          Rd
          Rn
          U
          Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 29 23)) == (0b1011100#7 : (BitVec 7))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0x872#12 : (BitVec 12))))) : Bool) : Bool), 283, (do
        let Rd :=
          (BitVec.slice
            __opcode
            0
            5)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let sz :=
          (BitVec.slice
            __opcode
            22
            1)
        let U :=
          (BitVec.slice
            __opcode
            29
            1)
        let Q :=
          (BitVec.slice
            __opcode
            30
            1)
        (decode_fcvtau_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_tieaway_simd (real := real)
          Rd
          Rn
          sz
          U
          Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 30 24)) == (0b0011110#7 : (BitVec 7))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0x900#12 : (BitVec 12)))) : Bool) : Bool), 284, (do
        let Rd :=
          (BitVec.slice
            __opcode
            0
            5)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let opcode :=
          (BitVec.slice
            __opcode
            16
            3)
        let rmode :=
          (BitVec.slice
            __opcode
            19
            2)
        let ftype :=
          (BitVec.slice
            __opcode
            22
            2)
        let sf :=
          (BitVec.slice
            __opcode
            31
            1)
        (decode_fcvtas_float_aarch64_instrs_float_convert_int (real := real)
          Rd
          Rn
          opcode
          rmode
          ftype
          sf)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 30 24)) == (0b0011110#7 : (BitVec 7))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0x940#12 : (BitVec 12)))) : Bool) : Bool), 285, (do
        let Rd :=
          (BitVec.slice
            __opcode
            0
            5)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let opcode :=
          (BitVec.slice
            __opcode
            16
            3)
        let rmode :=
          (BitVec.slice
            __opcode
            19
            2)
        let ftype :=
          (BitVec.slice
            __opcode
            22
            2)
        let sf :=
          (BitVec.slice
            __opcode
            31
            1)
        (decode_fcvtau_float_aarch64_instrs_float_convert_int (real := real)
          Rd
          Rn
          opcode
          rmode
          ftype
          sf)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 30 24)) == (0b0011110#7 : (BitVec 7))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0xC00#12 : (BitVec 12)))) : Bool) : Bool), 286, (do
        let Rd :=
          (BitVec.slice
            __opcode
            0
            5)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let opcode :=
          (BitVec.slice
            __opcode
            16
            3)
        let rmode :=
          (BitVec.slice
            __opcode
            19
            2)
        let ftype :=
          (BitVec.slice
            __opcode
            22
            2)
        let sf :=
          (BitVec.slice
            __opcode
            31
            1)
        (decode_fcvtms_float_aarch64_instrs_float_convert_int (real := real)
          Rd
          Rn
          opcode
          rmode
          ftype
          sf)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 30 24)) == (0b0011110#7 : (BitVec 7))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0xC40#12 : (BitVec 12)))) : Bool) : Bool), 287, (do
        let Rd :=
          (BitVec.slice
            __opcode
            0
            5)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let opcode :=
          (BitVec.slice
            __opcode
            16
            3)
        let rmode :=
          (BitVec.slice
            __opcode
            19
            2)
        let ftype :=
          (BitVec.slice
            __opcode
            22
            2)
        let sf :=
          (BitVec.slice
            __opcode
            31
            1)
        (decode_fcvtmu_float_aarch64_instrs_float_convert_int (real := real)
          Rd
          Rn
          opcode
          rmode
          ftype
          sf)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 30 24)) == (0b0011110#7 : (BitVec 7))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0x800#12 : (BitVec 12)))) : Bool) : Bool), 288, (do
        let Rd :=
          (BitVec.slice
            __opcode
            0
            5)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let opcode :=
          (BitVec.slice
            __opcode
            16
            3)
        let rmode :=
          (BitVec.slice
            __opcode
            19
            2)
        let ftype :=
          (BitVec.slice
            __opcode
            22
            2)
        let sf :=
          (BitVec.slice
            __opcode
            31
            1)
        (decode_fcvtns_float_aarch64_instrs_float_convert_int (real := real)
          Rd
          Rn
          opcode
          rmode
          ftype
          sf)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 30 24)) == (0b0011110#7 : (BitVec 7))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0x840#12 : (BitVec 12)))) : Bool) : Bool), 289, (do
        let Rd :=
          (BitVec.slice
            __opcode
            0
            5)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let opcode :=
          (BitVec.slice
            __opcode
            16
            3)
        let rmode :=
          (BitVec.slice
            __opcode
            19
            2)
        let ftype :=
          (BitVec.slice
            __opcode
            22
            2)
        let sf :=
          (BitVec.slice
            __opcode
            31
            1)
        (decode_fcvtnu_float_aarch64_instrs_float_convert_int (real := real)
          Rd
          Rn
          opcode
          rmode
          ftype
          sf)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 30 24)) == (0b0011110#7 : (BitVec 7))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0xA00#12 : (BitVec 12)))) : Bool) : Bool), 290, (do
        let Rd :=
          (BitVec.slice
            __opcode
            0
            5)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let opcode :=
          (BitVec.slice
            __opcode
            16
            3)
        let rmode :=
          (BitVec.slice
            __opcode
            19
            2)
        let ftype :=
          (BitVec.slice
            __opcode
            22
            2)
        let sf :=
          (BitVec.slice
            __opcode
            31
            1)
        (decode_fcvtps_float_aarch64_instrs_float_convert_int (real := real)
          Rd
          Rn
          opcode
          rmode
          ftype
          sf)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 30 24)) == (0b0011110#7 : (BitVec 7))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0xA40#12 : (BitVec 12)))) : Bool) : Bool), 291, (do
        let Rd :=
          (BitVec.slice
            __opcode
            0
            5)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let opcode :=
          (BitVec.slice
            __opcode
            16
            3)
        let rmode :=
          (BitVec.slice
            __opcode
            19
            2)
        let ftype :=
          (BitVec.slice
            __opcode
            22
            2)
        let sf :=
          (BitVec.slice
            __opcode
            31
            1)
        (decode_fcvtpu_float_aarch64_instrs_float_convert_int (real := real)
          Rd
          Rn
          opcode
          rmode
          ftype
          sf)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 30 24)) == (0b0011110#7 : (BitVec 7))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0xE00#12 : (BitVec 12)))) : Bool) : Bool), 292, (do
        let Rd :=
          (BitVec.slice
            __opcode
            0
            5)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let opcode :=
          (BitVec.slice
            __opcode
            16
            3)
        let rmode :=
          (BitVec.slice
            __opcode
            19
            2)
        let ftype :=
          (BitVec.slice
            __opcode
            22
            2)
        let sf :=
          (BitVec.slice
            __opcode
            31
            1)
        (decode_fcvtzs_float_int_aarch64_instrs_float_convert_int (real := real)
          Rd
          Rn
          opcode
          rmode
          ftype
          sf)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 30 24)) == (0b0011110#7 : (BitVec 7))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0xE40#12 : (BitVec 12)))) : Bool) : Bool), 293, (do
        let Rd :=
          (BitVec.slice
            __opcode
            0
            5)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let opcode :=
          (BitVec.slice
            __opcode
            16
            3)
        let rmode :=
          (BitVec.slice
            __opcode
            19
            2)
        let ftype :=
          (BitVec.slice
            __opcode
            22
            2)
        let sf :=
          (BitVec.slice
            __opcode
            31
            1)
        (decode_fcvtzu_float_int_aarch64_instrs_float_convert_int (real := real)
          Rd
          Rn
          opcode
          rmode
          ftype
          sf)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b0001111001111110000000#22 : (BitVec 22))) : Bool) : Bool), 294, (do
        let Rd :=
          (BitVec.slice
            __opcode
            0
            5)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let opcode :=
          (BitVec.slice
            __opcode
            16
            3)
        let rmode :=
          (BitVec.slice
            __opcode
            19
            2)
        let ftype :=
          (BitVec.slice
            __opcode
            22
            2)
        let sf :=
          (BitVec.slice
            __opcode
            31
            1)
        (decode_fjcvtzs_aarch64_instrs_float_convert_int (real := real)
          Rd
          Rn
          opcode
          rmode
          ftype
          sf)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 30 24)) == (0b0011110#7 : (BitVec 7))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 21 20)) == (0b10#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 18 17)) == (0b11#2 : (BitVec 2))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000000#6 : (BitVec 6)))))) : Bool) : Bool), 295, (do
        let Rd :=
          (BitVec.slice
            __opcode
            0
            5)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let opcode :=
          (BitVec.slice
            __opcode
            16
            3)
        let rmode :=
          (BitVec.slice
            __opcode
            19
            2)
        let ftype :=
          (BitVec.slice
            __opcode
            22
            2)
        let sf :=
          (BitVec.slice
            __opcode
            31
            1)
        (decode_fmov_float_gen_aarch64_instrs_float_convert_int (real := real)
          Rd
          Rn
          opcode
          rmode
          ftype
          sf)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 30 24)) == (0b0011110#7 : (BitVec 7))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0x880#12 : (BitVec 12)))) : Bool) : Bool), 296, (do
        let Rd :=
          (BitVec.slice
            __opcode
            0
            5)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let opcode :=
          (BitVec.slice
            __opcode
            16
            3)
        let rmode :=
          (BitVec.slice
            __opcode
            19
            2)
        let ftype :=
          (BitVec.slice
            __opcode
            22
            2)
        let sf :=
          (BitVec.slice
            __opcode
            31
            1)
        (decode_scvtf_float_int_aarch64_instrs_float_convert_int (real := real)
          Rd
          Rn
          opcode
          rmode
          ftype
          sf)
        (pure false))⟩ ]

end
end IsaWitness.Std.Cycle.RegistryV2.Model
