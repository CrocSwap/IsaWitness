/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Site
public import ArmFull.Fn.M1328

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.exception

def dataProcFPSIMDSeg1Sites (real : Type) [SailReal real] (__opcode : BitVec 32) : List (Site Bool) := [
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b001110#6 : (BitVec 6))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0x812#12 : (BitVec 12))))) : Bool) : Bool), 125, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let size := (BitVec.slice __opcode 22 2)
        let U := (BitVec.slice __opcode 29 1)
        let Q := (BitVec.slice __opcode 30 1)
        (decode_cls_advsimd_aarch64_instrs_vector_arithmetic_unary_clsz Rd Rn size U Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b101110#6 : (BitVec 6))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0x812#12 : (BitVec 12))))) : Bool) : Bool), 126, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let size := (BitVec.slice __opcode 22 2)
        let U := (BitVec.slice __opcode 29 1)
        let Q := (BitVec.slice __opcode 30 1)
        (decode_clz_advsimd_aarch64_instrs_vector_arithmetic_unary_clsz Rd Rn size U Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x5E#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0x826#12 : (BitVec 12)))) : Bool) : Bool), 129, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let op := (BitVec.slice __opcode 12 1)
        let size := (BitVec.slice __opcode 22 2)
        let U := (BitVec.slice __opcode 29 1)
        (decode_cmeq_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd Rd
          Rn op size U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b001110#6 : (BitVec 6))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0x826#12 : (BitVec 12))))) : Bool) : Bool), 130, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let op := (BitVec.slice __opcode 12 1)
        let size := (BitVec.slice __opcode 22 2)
        let U := (BitVec.slice __opcode 29 1)
        let Q := (BitVec.slice __opcode 30 1)
        (decode_cmeq_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd
          Rd Rn op size U Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x7E#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0x822#12 : (BitVec 12)))) : Bool) : Bool), 131, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let op := (BitVec.slice __opcode 12 1)
        let size := (BitVec.slice __opcode 22 2)
        let U := (BitVec.slice __opcode 29 1)
        (decode_cmge_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd
          Rd Rn op size U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b101110#6 : (BitVec 6))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0x822#12 : (BitVec 12))))) : Bool) : Bool), 132, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let op := (BitVec.slice __opcode 12 1)
        let size := (BitVec.slice __opcode 22 2)
        let U := (BitVec.slice __opcode 29 1)
        let Q := (BitVec.slice __opcode 30 1)
        (decode_cmge_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd
          Rd Rn op size U Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x5E#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0x822#12 : (BitVec 12)))) : Bool) : Bool), 133, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let op := (BitVec.slice __opcode 12 1)
        let size := (BitVec.slice __opcode 22 2)
        let U := (BitVec.slice __opcode 29 1)
        (decode_cmgt_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd
          Rd Rn op size U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b001110#6 : (BitVec 6))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0x822#12 : (BitVec 12))))) : Bool) : Bool), 134, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let op := (BitVec.slice __opcode 12 1)
        let size := (BitVec.slice __opcode 22 2)
        let U := (BitVec.slice __opcode 29 1)
        let Q := (BitVec.slice __opcode 30 1)
        (decode_cmgt_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd
          Rd Rn op size U Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x7E#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0x826#12 : (BitVec 12)))) : Bool) : Bool), 135, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let op := (BitVec.slice __opcode 12 1)
        let size := (BitVec.slice __opcode 22 2)
        let U := (BitVec.slice __opcode 29 1)
        (decode_cmle_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd
          Rd Rn op size U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b101110#6 : (BitVec 6))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0x826#12 : (BitVec 12))))) : Bool) : Bool), 136, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let op := (BitVec.slice __opcode 12 1)
        let size := (BitVec.slice __opcode 22 2)
        let U := (BitVec.slice __opcode 29 1)
        let Q := (BitVec.slice __opcode 30 1)
        (decode_cmle_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd
          Rd Rn op size U Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x7E#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b100011#6 : (BitVec 6))))) : Bool) : Bool), 137, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let Rm := (BitVec.slice __opcode 16 5)
        let size := (BitVec.slice __opcode 22 2)
        let U := (BitVec.slice __opcode 29 1)
        (decode_cmeq_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_sisd
          Rd Rn Rm size U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b101110#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b100011#6 : (BitVec 6)))))) : Bool) : Bool), 138, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let Rm := (BitVec.slice __opcode 16 5)
        let size := (BitVec.slice __opcode 22 2)
        let U := (BitVec.slice __opcode 29 1)
        let Q := (BitVec.slice __opcode 30 1)
        (decode_cmeq_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_simd
          Rd Rn Rm size U Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x5E#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b100011#6 : (BitVec 6))))) : Bool) : Bool), 139, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let Rm := (BitVec.slice __opcode 16 5)
        let size := (BitVec.slice __opcode 22 2)
        let U := (BitVec.slice __opcode 29 1)
        (decode_cmtst_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_sisd
          Rd Rn Rm size U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b001110#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b100011#6 : (BitVec 6)))))) : Bool) : Bool), 140, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let Rm := (BitVec.slice __opcode 16 5)
        let size := (BitVec.slice __opcode 22 2)
        let U := (BitVec.slice __opcode 29 1)
        let Q := (BitVec.slice __opcode 30 1)
        (decode_cmtst_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_simd
          Rd Rn Rm size U Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x5E#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001111#6 : (BitVec 6))))) : Bool) : Bool), 141, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let eq := (BitVec.slice __opcode 11 1)
        let Rm := (BitVec.slice __opcode 16 5)
        let size :=
          (BitVec.slice __opcode 22 2)
        let U := (BitVec.slice __opcode 29 1)
        (decode_cmge_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd
          Rd Rn eq Rm size U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b001110#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001111#6 : (BitVec 6)))))) : Bool) : Bool), 142, (do
        let Rd :=
          (BitVec.slice __opcode 0 5)
        let Rn :=
          (BitVec.slice __opcode 5 5)
        let eq :=
          (BitVec.slice __opcode 11 1)
        let Rm :=
          (BitVec.slice __opcode 16 5)
        let size :=
          (BitVec.slice __opcode 22 2)
        let U :=
          (BitVec.slice __opcode 29 1)
        let Q :=
          (BitVec.slice __opcode 30 1)
        (decode_cmge_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd
          Rd Rn eq Rm size U Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x5E#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001101#6 : (BitVec 6))))) : Bool) : Bool), 143, (do
        let Rd :=
          (BitVec.slice __opcode 0 5)
        let Rn :=
          (BitVec.slice __opcode 5 5)
        let eq :=
          (BitVec.slice __opcode 11 1)
        let Rm :=
          (BitVec.slice __opcode 16 5)
        let size :=
          (BitVec.slice __opcode 22 2)
        let U :=
          (BitVec.slice __opcode 29 1)
        (decode_cmgt_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd
          Rd Rn eq Rm size U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b001110#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001101#6 : (BitVec 6)))))) : Bool) : Bool), 144, (do
        let Rd :=
          (BitVec.slice __opcode 0
            5)
        let Rn :=
          (BitVec.slice __opcode 5
            5)
        let eq :=
          (BitVec.slice __opcode
            11 1)
        let Rm :=
          (BitVec.slice __opcode
            16 5)
        let size :=
          (BitVec.slice __opcode
            22 2)
        let U :=
          (BitVec.slice __opcode
            29 1)
        let Q :=
          (BitVec.slice __opcode
            30 1)
        (decode_cmgt_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd
          Rd Rn eq Rm size U Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x7E#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001101#6 : (BitVec 6))))) : Bool) : Bool), 145, (do
        let Rd :=
          (BitVec.slice
            __opcode 0 5)
        let Rn :=
          (BitVec.slice
            __opcode 5 5)
        let eq :=
          (BitVec.slice
            __opcode 11 1)
        let Rm :=
          (BitVec.slice
            __opcode 16 5)
        let size :=
          (BitVec.slice
            __opcode 22 2)
        let U :=
          (BitVec.slice
            __opcode 29 1)
        (decode_cmhi_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd
          Rd Rn eq Rm size U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b101110#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001101#6 : (BitVec 6)))))) : Bool) : Bool), 146, (do
        let Rd :=
          (BitVec.slice
            __opcode 0 5)
        let Rn :=
          (BitVec.slice
            __opcode 5 5)
        let eq :=
          (BitVec.slice
            __opcode 11 1)
        let Rm :=
          (BitVec.slice
            __opcode 16 5)
        let size :=
          (BitVec.slice
            __opcode 22 2)
        let U :=
          (BitVec.slice
            __opcode 29 1)
        let Q :=
          (BitVec.slice
            __opcode 30 1)
        (decode_cmhi_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd
          Rd Rn eq Rm size
          U Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x7E#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001111#6 : (BitVec 6))))) : Bool) : Bool), 147, (do
        let Rd :=
          (BitVec.slice
            __opcode 0
            5)
        let Rn :=
          (BitVec.slice
            __opcode 5
            5)
        let eq :=
          (BitVec.slice
            __opcode
            11 1)
        let Rm :=
          (BitVec.slice
            __opcode
            16 5)
        let size :=
          (BitVec.slice
            __opcode
            22 2)
        let U :=
          (BitVec.slice
            __opcode
            29 1)
        (decode_cmhs_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd
          Rd Rn eq Rm
          size U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b101110#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001111#6 : (BitVec 6)))))) : Bool) : Bool), 148, (do
        let Rd :=
          (BitVec.slice
            __opcode
            0 5)
        let Rn :=
          (BitVec.slice
            __opcode
            5 5)
        let eq :=
          (BitVec.slice
            __opcode
            11 1)
        let Rm :=
          (BitVec.slice
            __opcode
            16 5)
        let size :=
          (BitVec.slice
            __opcode
            22 2)
        let U :=
          (BitVec.slice
            __opcode
            29 1)
        let Q :=
          (BitVec.slice
            __opcode
            30 1)
        (decode_cmhs_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd
          Rd Rn eq
          Rm size
          U Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x5E#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0x82A#12 : (BitVec 12)))) : Bool) : Bool), 149, (do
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
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        (decode_cmlt_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_lessthan_sisd
          Rd
          Rn
          size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b001110#6 : (BitVec 6))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0x82A#12 : (BitVec 12))))) : Bool) : Bool), 150, (do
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
        (decode_cmlt_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_lessthan_simd
          Rd
          Rn
          size
          Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b001110#6 : (BitVec 6))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0x816#12 : (BitVec 12))))) : Bool) : Bool), 152, (do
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
        (decode_cnt_advsimd_aarch64_instrs_vector_arithmetic_unary_cnt
          Rd
          Rn
          size
          Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01011110000#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000001#6 : (BitVec 6)))) : Bool) : Bool), 199, (do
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
        let imm5 :=
          (BitVec.slice
            __opcode
            16
            5)
        (decode_dup_advsimd_elt_aarch64_instrs_vector_transfer_vector_cpy_dup_sisd
          Rd
          Rn
          imm5)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 29 21)) == (0b001110000#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000001#6 : (BitVec 6))))) : Bool) : Bool), 200, (do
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
        let imm5 :=
          (BitVec.slice
            __opcode
            16
            5)
        let Q :=
          (BitVec.slice
            __opcode
            30
            1)
        (decode_dup_advsimd_elt_aarch64_instrs_vector_transfer_vector_cpy_dup_simd
          Rd
          Rn
          imm5
          Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 29 21)) == (0b001110000#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000011#6 : (BitVec 6))))) : Bool) : Bool), 201, (do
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
        let imm5 :=
          (BitVec.slice
            __opcode
            16
            5)
        let Q :=
          (BitVec.slice
            __opcode
            30
            1)
        (decode_dup_advsimd_gen_aarch64_instrs_vector_transfer_integer_dup
          Rd
          Rn
          imm5
          Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11001110000#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1)))) : Bool) : Bool), 202, (do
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
        let Ra :=
          (BitVec.slice
            __opcode
            10
            5)
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
        (decode_eor3_advsimd_aarch64_instrs_vector_crypto_sha3_eor3
          Rd
          Rn
          Ra
          Rm)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 29 21)) == (0b101110000#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 10 10)) == (0#1 : (BitVec 1)))))) : Bool) : Bool), 205, (do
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
        let imm4 :=
          (BitVec.slice
            __opcode
            11
            4)
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
        let Q :=
          (BitVec.slice
            __opcode
            30
            1)
        (decode_ext_advsimd_aarch64_instrs_vector_transfer_vector_extract
          Rd
          Rn
          imm4
          Rm
          Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01111110110#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000101#6 : (BitVec 6)))) : Bool) : Bool), 207, (do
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
        (decode_fabd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_fp16_sisd (real := real)
          Rd
          Rn
          Rm)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b011111101#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b110101#6 : (BitVec 6))))) : Bool) : Bool), 208, (do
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
        (decode_fabd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_fp_sisd (real := real)
          Rd
          Rn
          Rm
          sz)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 29 21)) == (0b101110110#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000101#6 : (BitVec 6))))) : Bool) : Bool), 209, (do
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
        (decode_fabd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_fp16_simd (real := real)
          Rd
          Rn
          Rm
          U
          Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 29 23)) == (0b1011101#7 : (BitVec 7))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b110101#6 : (BitVec 6)))))) : Bool) : Bool), 210, (do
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
        (decode_fabd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_fp_simd (real := real)
          Rd
          Rn
          Rm
          sz
          U
          Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x1E#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0x830#12 : (BitVec 12)))) : Bool) : Bool), 211, (do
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
        let opc :=
          (BitVec.slice
            __opcode
            15
            2)
        let ftype :=
          (BitVec.slice
            __opcode
            22
            2)
        (decode_fabs_float_aarch64_instrs_float_arithmetic_unary (real := real)
          Rd
          Rn
          opc
          ftype)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x1E#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0x810#12 : (BitVec 12)))) : Bool) : Bool), 212, (do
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
        let opc :=
          (BitVec.slice
            __opcode
            15
            2)
        let ftype :=
          (BitVec.slice
            __opcode
            22
            2)
        (decode_fmov_float_aarch64_instrs_float_arithmetic_unary (real := real)
          Rd
          Rn
          opc
          ftype)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x1E#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0x850#12 : (BitVec 12)))) : Bool) : Bool), 213, (do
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
        let opc :=
          (BitVec.slice
            __opcode
            15
            2)
        let ftype :=
          (BitVec.slice
            __opcode
            22
            2)
        (decode_fneg_float_aarch64_instrs_float_arithmetic_unary (real := real)
          Rd
          Rn
          opc
          ftype)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x1E#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0x870#12 : (BitVec 12)))) : Bool) : Bool), 214, (do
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
        let opc :=
          (BitVec.slice
            __opcode
            15
            2)
        let ftype :=
          (BitVec.slice
            __opcode
            22
            2)
        (decode_fsqrt_float_aarch64_instrs_float_arithmetic_unary (real := real)
          Rd
          Rn
          opc
          ftype)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 20) (Sail.BitVec.extractLsb __opcode 29 10)) == (0x3BE3E#20 : (BitVec 20)))) : Bool) : Bool), 215, (do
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
        (decode_fabs_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_fp16 (real := real)
          Rd
          Rn
          U
          Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 29 23)) == (0b0011101#7 : (BitVec 7))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0x83E#12 : (BitVec 12))))) : Bool) : Bool), 216, (do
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
        (decode_fabs_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_float (real := real)
          Rd
          Rn
          sz
          U
          Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 20) (Sail.BitVec.extractLsb __opcode 29 10)) == (0xBBE3E#20 : (BitVec 20)))) : Bool) : Bool), 217, (do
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
        (decode_fneg_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_fp16 (real := real)
          Rd
          Rn
          U
          Q)
        (pure false))⟩ ]

end
end IsaWitness.Std.Cycle.RegistryV2.Model
