/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Site
public import ArmFull.Fn.M1511

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.exception

def dataProcFPSIMDSeg2Sites (real : Type) [SailReal real] (__opcode : BitVec 32) : List (Site Bool) := [
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 29 23)) == (0b1011101#7 : (BitVec 7))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0x83E#12 : (BitVec 12))))) : Bool) : Bool), 218, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let sz := (BitVec.slice __opcode 22 1)
        let U := (BitVec.slice __opcode 29 1)
        let Q := (BitVec.slice __opcode 30 1)
        (decode_fneg_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_float (real := real) Rd Rn sz U Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01111110010#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001011#6 : (BitVec 6)))) : Bool) : Bool), 219, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let ac := (BitVec.slice __opcode 11 1)
        let Rm := (BitVec.slice __opcode 16 5)
        let E := (BitVec.slice __opcode 23 1)
        let U := (BitVec.slice __opcode 29 1)
        (decode_facge_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_fp16_sisd (real := real) Rd Rn
          ac Rm E U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b011111100#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111011#6 : (BitVec 6))))) : Bool) : Bool), 220, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let ac := (BitVec.slice __opcode 11 1)
        let Rm := (BitVec.slice __opcode 16 5)
        let sz := (BitVec.slice __opcode 22 1)
        let E := (BitVec.slice __opcode 23 1)
        let U := (BitVec.slice __opcode 29 1)
        (decode_facge_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_fp_sisd (real := real) Rd
          Rn ac Rm sz E U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 29 21)) == (0b101110010#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001011#6 : (BitVec 6))))) : Bool) : Bool), 221, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let ac := (BitVec.slice __opcode 11 1)
        let Rm := (BitVec.slice __opcode 16 5)
        let E := (BitVec.slice __opcode 23 1)
        let U := (BitVec.slice __opcode 29 1)
        let Q := (BitVec.slice __opcode 30 1)
        (decode_facge_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_fp16_simd (real := real)
          Rd Rn ac Rm E U Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 29 23)) == (0b1011100#7 : (BitVec 7))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111011#6 : (BitVec 6)))))) : Bool) : Bool), 222, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let ac := (BitVec.slice __opcode 11 1)
        let Rm := (BitVec.slice __opcode 16 5)
        let sz := (BitVec.slice __opcode 22 1)
        let E := (BitVec.slice __opcode 23 1)
        let U := (BitVec.slice __opcode 29 1)
        let Q := (BitVec.slice __opcode 30 1)
        (decode_facge_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_fp_simd (real := real)
          Rd Rn ac Rm sz E U Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01111110110#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001011#6 : (BitVec 6)))) : Bool) : Bool), 223, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let ac := (BitVec.slice __opcode 11 1)
        let Rm := (BitVec.slice __opcode 16 5)
        let E := (BitVec.slice __opcode 23 1)
        let U := (BitVec.slice __opcode 29 1)
        (decode_facgt_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_fp16_sisd (real := real)
          Rd Rn ac Rm E U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b011111101#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111011#6 : (BitVec 6))))) : Bool) : Bool), 224, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let ac := (BitVec.slice __opcode 11 1)
        let Rm := (BitVec.slice __opcode 16 5)
        let sz := (BitVec.slice __opcode 22 1)
        let E := (BitVec.slice __opcode 23 1)
        let U := (BitVec.slice __opcode 29 1)
        (decode_facgt_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_fp_sisd (real := real)
          Rd Rn ac Rm sz E U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 29 21)) == (0b101110110#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001011#6 : (BitVec 6))))) : Bool) : Bool), 225, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let ac := (BitVec.slice __opcode 11 1)
        let Rm := (BitVec.slice __opcode 16 5)
        let E := (BitVec.slice __opcode 23 1)
        let U := (BitVec.slice __opcode 29 1)
        let Q := (BitVec.slice __opcode 30 1)
        (decode_facgt_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_fp16_simd (real := real)
          Rd Rn ac Rm E U Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 29 23)) == (0b1011101#7 : (BitVec 7))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111011#6 : (BitVec 6)))))) : Bool) : Bool), 226, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let ac := (BitVec.slice __opcode 11 1)
        let Rm := (BitVec.slice __opcode 16 5)
        let sz := (BitVec.slice __opcode 22 1)
        let E := (BitVec.slice __opcode 23 1)
        let U := (BitVec.slice __opcode 29 1)
        let Q := (BitVec.slice __opcode 30 1)
        (decode_facgt_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_fp_simd (real := real)
          Rd Rn ac Rm sz E U Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01011110010#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001001#6 : (BitVec 6)))) : Bool) : Bool), 227, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let ac := (BitVec.slice __opcode 11 1)
        let Rm := (BitVec.slice __opcode 16 5)
        let E := (BitVec.slice __opcode 23 1)
        let U := (BitVec.slice __opcode 29 1)
        (decode_fcmeq_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_fp16_sisd (real := real)
          Rd Rn ac Rm E U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b010111100#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111001#6 : (BitVec 6))))) : Bool) : Bool), 228, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let ac := (BitVec.slice __opcode 11 1)
        let Rm := (BitVec.slice __opcode 16 5)
        let sz := (BitVec.slice __opcode 22 1)
        let E := (BitVec.slice __opcode 23 1)
        let U := (BitVec.slice __opcode 29 1)
        (decode_fcmeq_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_fp_sisd (real := real)
          Rd Rn ac Rm sz E U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 29 21)) == (0b001110010#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001001#6 : (BitVec 6))))) : Bool) : Bool), 229, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let ac := (BitVec.slice __opcode 11 1)
        let Rm := (BitVec.slice __opcode 16 5)
        let E := (BitVec.slice __opcode 23 1)
        let U := (BitVec.slice __opcode 29 1)
        let Q := (BitVec.slice __opcode 30 1)
        (decode_fcmeq_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_fp16_simd (real := real)
          Rd Rn ac Rm E U Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 29 23)) == (0b0011100#7 : (BitVec 7))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111001#6 : (BitVec 6)))))) : Bool) : Bool), 230, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let ac := (BitVec.slice __opcode 11 1)
        let Rm := (BitVec.slice __opcode 16 5)
        let sz := (BitVec.slice __opcode 22 1)
        let E := (BitVec.slice __opcode 23 1)
        let U := (BitVec.slice __opcode 29 1)
        let Q := (BitVec.slice __opcode 30 1)
        (decode_fcmeq_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_fp_simd (real := real)
          Rd Rn ac Rm sz E U Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01111110010#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001001#6 : (BitVec 6)))) : Bool) : Bool), 231, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let ac := (BitVec.slice __opcode 11 1)
        let Rm := (BitVec.slice __opcode 16 5)
        let E := (BitVec.slice __opcode 23 1)
        let U := (BitVec.slice __opcode 29 1)
        (decode_fcmge_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_fp16_sisd (real := real)
          Rd Rn ac Rm E U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b011111100#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111001#6 : (BitVec 6))))) : Bool) : Bool), 232, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let ac := (BitVec.slice __opcode 11 1)
        let Rm := (BitVec.slice __opcode 16 5)
        let sz := (BitVec.slice __opcode 22 1)
        let E := (BitVec.slice __opcode 23 1)
        let U := (BitVec.slice __opcode 29 1)
        (decode_fcmge_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_fp_sisd (real := real)
          Rd Rn ac Rm sz E U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 29 21)) == (0b101110010#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001001#6 : (BitVec 6))))) : Bool) : Bool), 233, (do
        let Rd :=
          (BitVec.slice __opcode 0 5)
        let Rn :=
          (BitVec.slice __opcode 5 5)
        let ac :=
          (BitVec.slice __opcode 11 1)
        let Rm :=
          (BitVec.slice __opcode 16 5)
        let E :=
          (BitVec.slice __opcode 23 1)
        let U :=
          (BitVec.slice __opcode 29 1)
        let Q :=
          (BitVec.slice __opcode 30 1)
        (decode_fcmge_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_fp16_simd (real := real)
          Rd Rn ac Rm E U Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 29 23)) == (0b1011100#7 : (BitVec 7))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111001#6 : (BitVec 6)))))) : Bool) : Bool), 234, (do
        let Rd :=
          (BitVec.slice __opcode 0 5)
        let Rn :=
          (BitVec.slice __opcode 5 5)
        let ac :=
          (BitVec.slice __opcode 11 1)
        let Rm :=
          (BitVec.slice __opcode 16 5)
        let sz :=
          (BitVec.slice __opcode 22 1)
        let E :=
          (BitVec.slice __opcode 23 1)
        let U :=
          (BitVec.slice __opcode 29 1)
        let Q :=
          (BitVec.slice __opcode 30 1)
        (decode_fcmge_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_fp_simd (real := real)
          Rd Rn ac Rm sz E U Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01111110110#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001001#6 : (BitVec 6)))) : Bool) : Bool), 235, (do
        let Rd :=
          (BitVec.slice __opcode 0
            5)
        let Rn :=
          (BitVec.slice __opcode 5
            5)
        let ac :=
          (BitVec.slice __opcode
            11 1)
        let Rm :=
          (BitVec.slice __opcode
            16 5)
        let E :=
          (BitVec.slice __opcode
            23 1)
        let U :=
          (BitVec.slice __opcode
            29 1)
        (decode_fcmgt_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_fp16_sisd (real := real)
          Rd Rn ac Rm E U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b011111101#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111001#6 : (BitVec 6))))) : Bool) : Bool), 236, (do
        let Rd :=
          (BitVec.slice
            __opcode 0 5)
        let Rn :=
          (BitVec.slice
            __opcode 5 5)
        let ac :=
          (BitVec.slice
            __opcode 11 1)
        let Rm :=
          (BitVec.slice
            __opcode 16 5)
        let sz :=
          (BitVec.slice
            __opcode 22 1)
        let E :=
          (BitVec.slice
            __opcode 23 1)
        let U :=
          (BitVec.slice
            __opcode 29 1)
        (decode_fcmgt_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_fp_sisd (real := real)
          Rd Rn ac Rm sz E U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 29 21)) == (0b101110110#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001001#6 : (BitVec 6))))) : Bool) : Bool), 237, (do
        let Rd :=
          (BitVec.slice
            __opcode 0 5)
        let Rn :=
          (BitVec.slice
            __opcode 5 5)
        let ac :=
          (BitVec.slice
            __opcode 11 1)
        let Rm :=
          (BitVec.slice
            __opcode 16 5)
        let E :=
          (BitVec.slice
            __opcode 23 1)
        let U :=
          (BitVec.slice
            __opcode 29 1)
        let Q :=
          (BitVec.slice
            __opcode 30 1)
        (decode_fcmgt_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_fp16_simd (real := real)
          Rd Rn ac Rm E U
          Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 29 23)) == (0b1011101#7 : (BitVec 7))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111001#6 : (BitVec 6)))))) : Bool) : Bool), 238, (do
        let Rd :=
          (BitVec.slice
            __opcode 0
            5)
        let Rn :=
          (BitVec.slice
            __opcode 5
            5)
        let ac :=
          (BitVec.slice
            __opcode
            11 1)
        let Rm :=
          (BitVec.slice
            __opcode
            16 5)
        let sz :=
          (BitVec.slice
            __opcode
            22 1)
        let E :=
          (BitVec.slice
            __opcode
            23 1)
        let U :=
          (BitVec.slice
            __opcode
            29 1)
        let Q :=
          (BitVec.slice
            __opcode
            30 1)
        (decode_fcmgt_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_fp_simd (real := real)
          Rd Rn ac Rm
          sz E U Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 29 21)) == (0b001110010#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000101#6 : (BitVec 6))))) : Bool) : Bool), 239, (do
        let Rd :=
          (BitVec.slice
            __opcode
            0 5)
        let Rn :=
          (BitVec.slice
            __opcode
            5 5)
        let Rm :=
          (BitVec.slice
            __opcode
            16 5)
        let U :=
          (BitVec.slice
            __opcode
            29 1)
        let Q :=
          (BitVec.slice
            __opcode
            30 1)
        (decode_fadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_fp16 (real := real)
          Rd Rn Rm
          U Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 29 23)) == (0b0011100#7 : (BitVec 7))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b110101#6 : (BitVec 6)))))) : Bool) : Bool), 240, (do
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
        let Rm :=
          (BitVec.slice
            __opcode
            16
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
        (decode_fadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_fp (real := real)
          Rd
          Rn
          Rm
          sz U
          Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 29 21)) == (0b101110010#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000101#6 : (BitVec 6))))) : Bool) : Bool), 241, (do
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
        let Rm :=
          (BitVec.slice
            __opcode
            16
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
        (decode_faddp_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_add_fp16 (real := real)
          Rd
          Rn
          Rm
          U
          Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 29 23)) == (0b1011100#7 : (BitVec 7))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b110101#6 : (BitVec 6)))))) : Bool) : Bool), 242, (do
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
        let Rm :=
          (BitVec.slice
            __opcode
            16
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
        (decode_faddp_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_add_fp (real := real)
          Rd
          Rn
          Rm
          sz
          U
          Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x1E#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001010#6 : (BitVec 6))))) : Bool) : Bool), 243, (do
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
        let op :=
          (BitVec.slice
            __opcode
            12
            1)
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
        let ftype :=
          (BitVec.slice
            __opcode
            22
            2)
        (decode_fadd_float_aarch64_instrs_float_arithmetic_add_sub (real := real)
          Rd
          Rn
          op
          Rm
          ftype)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x1E#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001110#6 : (BitVec 6))))) : Bool) : Bool), 244, (do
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
        let op :=
          (BitVec.slice
            __opcode
            12
            1)
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
        let ftype :=
          (BitVec.slice
            __opcode
            22
            2)
        (decode_fsub_float_aarch64_instrs_float_arithmetic_add_sub (real := real)
          Rd
          Rn
          op
          Rm
          ftype)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b010111100#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0xC36#12 : (BitVec 12)))) : Bool) : Bool), 245, (do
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
        (decode_faddp_advsimd_pair_aarch64_instrs_vector_reduce_fp16_add_sisd (real := real)
          Rd
          Rn
          sz)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b011111100#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0xC36#12 : (BitVec 12)))) : Bool) : Bool), 246, (do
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
        (decode_faddp_advsimd_pair_aarch64_instrs_vector_reduce_fp_add_sisd (real := real)
          Rd
          Rn
          sz)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b101110#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b111#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b01#2 : (BitVec 2))))))) : Bool) : Bool), 247, (do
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
        let rot :=
          (BitVec.slice
            __opcode
            12
            1)
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let Q :=
          (BitVec.slice
            __opcode
            30
            1)
        (decode_fcadd_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_add_fp_complex (real := real)
          Rd
          Rn
          rot
          Rm
          size
          Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x1E#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b01#2 : (BitVec 2))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1)))))) : Bool) : Bool), 248, (do
        let nzcv :=
          (BitVec.slice
            __opcode
            0
            4)
        let op :=
          (BitVec.slice
            __opcode
            4
            1)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let cond :=
          (BitVec.slice
            __opcode
            12
            4)
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
        let ftype :=
          (BitVec.slice
            __opcode
            22
            2)
        (decode_fccmp_float_aarch64_instrs_float_compare_cond (real := real)
          nzcv
          op
          Rn
          cond
          Rm
          ftype)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x1E#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b01#2 : (BitVec 2))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (1#1 : (BitVec 1)))))) : Bool) : Bool), 249, (do
        let nzcv :=
          (BitVec.slice
            __opcode
            0
            4)
        let op :=
          (BitVec.slice
            __opcode
            4
            1)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let cond :=
          (BitVec.slice
            __opcode
            12
            4)
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
        let ftype :=
          (BitVec.slice
            __opcode
            22
            2)
        (decode_fccmpe_float_aarch64_instrs_float_compare_cond (real := real)
          nzcv
          op
          Rn
          cond
          Rm
          ftype)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b0101111011111000110110#22 : (BitVec 22))) : Bool) : Bool), 250, (do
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
        let op :=
          (BitVec.slice
            __opcode
            12
            1)
        let U :=
          (BitVec.slice
            __opcode
            29
            1)
        (decode_fcmeq_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_fp16_bulk_sisd (real := real)
          Rd
          Rn
          op
          U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b010111101#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0x836#12 : (BitVec 12)))) : Bool) : Bool), 251, (do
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
        let op :=
          (BitVec.slice
            __opcode
            12
            1)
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
        (decode_fcmeq_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_float_bulk_sisd (real := real)
          Rd
          Rn
          op
          sz
          U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 20) (Sail.BitVec.extractLsb __opcode 29 10)) == (0x3BE36#20 : (BitVec 20)))) : Bool) : Bool), 252, (do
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
        let op :=
          (BitVec.slice
            __opcode
            12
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
        (decode_fcmeq_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_fp16_bulk_simd (real := real)
          Rd
          Rn
          op
          U
          Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 29 23)) == (0b0011101#7 : (BitVec 7))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0x836#12 : (BitVec 12))))) : Bool) : Bool), 253, (do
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
        let op :=
          (BitVec.slice
            __opcode
            12
            1)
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
        (decode_fcmeq_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_float_bulk_simd (real := real)
          Rd
          Rn
          op
          sz
          U
          Q)
        (pure false))⟩ ]

end
end IsaWitness.Std.Cycle.RegistryV2.Model
