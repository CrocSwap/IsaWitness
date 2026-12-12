/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Site
public import ArmFull.Fn.M1510

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.exception

def dataProcFPSIMDSeg0Sites (real : Type) [SailReal real] (__opcode : BitVec 32) : List (Site Bool) := [
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x5E#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0x82E#12 : (BitVec 12)))) : Bool) : Bool), 2, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let size := (BitVec.slice __opcode 22 2)
        let U := (BitVec.slice __opcode 29 1)
        (decode_abs_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_sisd Rd Rn size U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b001110#6 : (BitVec 6))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0x82E#12 : (BitVec 12))))) : Bool) : Bool), 3, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let size := (BitVec.slice __opcode 22 2)
        let U := (BitVec.slice __opcode 29 1)
        let Q := (BitVec.slice __opcode 30 1)
        (decode_abs_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_simd Rd Rn size U
          Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x7E#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0x82E#12 : (BitVec 12)))) : Bool) : Bool), 4, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let size := (BitVec.slice __opcode 22 2)
        let U := (BitVec.slice __opcode 29 1)
        (decode_neg_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_sisd Rd Rn
          size U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b101110#6 : (BitVec 6))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0x82E#12 : (BitVec 12))))) : Bool) : Bool), 5, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let size := (BitVec.slice __opcode 22 2)
        let U := (BitVec.slice __opcode 29 1)
        let Q := (BitVec.slice __opcode 30 1)
        (decode_neg_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_simd Rd Rn
          size U Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x5E#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b100001#6 : (BitVec 6))))) : Bool) : Bool), 10, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let Rm := (BitVec.slice __opcode 16 5)
        let size := (BitVec.slice __opcode 22 2)
        let U := (BitVec.slice __opcode 29 1)
        (decode_add_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_sisd
          Rd Rn Rm size U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b001110#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b100001#6 : (BitVec 6)))))) : Bool) : Bool), 11, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let Rm := (BitVec.slice __opcode 16 5)
        let size := (BitVec.slice __opcode 22 2)
        let U := (BitVec.slice __opcode 29 1)
        let Q := (BitVec.slice __opcode 30 1)
        (decode_add_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_simd
          Rd Rn Rm size U Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x7E#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b100001#6 : (BitVec 6))))) : Bool) : Bool), 12, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let Rm := (BitVec.slice __opcode 16 5)
        let size := (BitVec.slice __opcode 22 2)
        let U := (BitVec.slice __opcode 29 1)
        (decode_sub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_sisd
          Rd Rn Rm size U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b101110#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b100001#6 : (BitVec 6)))))) : Bool) : Bool), 13, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let Rm := (BitVec.slice __opcode 16 5)
        let size := (BitVec.slice __opcode 22 2)
        let U := (BitVec.slice __opcode 29 1)
        let Q := (BitVec.slice __opcode 30 1)
        (decode_sub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_simd
          Rd Rn Rm size U Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b001110#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b010000#6 : (BitVec 6)))))) : Bool) : Bool), 27, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let o1 := (BitVec.slice __opcode 13 1)
        let Rm := (BitVec.slice __opcode 16 5)
        let size := (BitVec.slice __opcode 22 2)
        let U := (BitVec.slice __opcode 29 1)
        let Q := (BitVec.slice __opcode 30 1)
        (decode_addhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow
          Rd Rn o1 Rm size U Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b101110#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b010000#6 : (BitVec 6)))))) : Bool) : Bool), 28, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let o1 := (BitVec.slice __opcode 13 1)
        let Rm := (BitVec.slice __opcode 16 5)
        let size := (BitVec.slice __opcode 22 2)
        let U := (BitVec.slice __opcode 29 1)
        let Q := (BitVec.slice __opcode 30 1)
        (decode_raddhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow
          Rd Rn o1 Rm size U Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b101110#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b011000#6 : (BitVec 6)))))) : Bool) : Bool), 29, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let o1 := (BitVec.slice __opcode 13 1)
        let Rm := (BitVec.slice __opcode 16 5)
        let size := (BitVec.slice __opcode 22 2)
        let U := (BitVec.slice __opcode 29 1)
        let Q := (BitVec.slice __opcode 30 1)
        (decode_rsubhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow
          Rd Rn o1 Rm size U Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b001110#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b011000#6 : (BitVec 6)))))) : Bool) : Bool), 30, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let o1 := (BitVec.slice __opcode 13 1)
        let Rm := (BitVec.slice __opcode 16 5)
        let size := (BitVec.slice __opcode 22 2)
        let U := (BitVec.slice __opcode 29 1)
        let Q := (BitVec.slice __opcode 30 1)
        (decode_subhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow
          Rd Rn o1 Rm size U Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b001110#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b101111#6 : (BitVec 6)))))) : Bool) : Bool), 31, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let Rm := (BitVec.slice __opcode 16 5)
        let size := (BitVec.slice __opcode 22 2)
        let Q := (BitVec.slice __opcode 30 1)
        (decode_addp_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_pair
          Rd Rn Rm size Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x5E#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0xC6E#12 : (BitVec 12)))) : Bool) : Bool), 32, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let size := (BitVec.slice __opcode 22 2)
        (decode_addp_advsimd_pair_aarch64_instrs_vector_reduce_add_sisd (real := real)
          Rd Rn size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b001110#6 : (BitVec 6))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0xC6E#12 : (BitVec 12))))) : Bool) : Bool), 33, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let size :=
          (BitVec.slice __opcode 22 2)
        let Q := (BitVec.slice __opcode 30 1)
        (decode_addv_advsimd_aarch64_instrs_vector_reduce_add_simd (real := real)
          Rd Rn size Q)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b0100111000101000010110#22 : (BitVec 22))) : Bool) : Bool), 36, (do
        let Rd :=
          (BitVec.slice __opcode 0 5)
        let Rn :=
          (BitVec.slice __opcode 5 5)
        let D :=
          (BitVec.slice __opcode 12 1)
        (decode_aesd_advsimd_aarch64_instrs_vector_crypto_aes_round
          Rd Rn D)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b0100111000101000010010#22 : (BitVec 22))) : Bool) : Bool), 37, (do
        let Rd :=
          (BitVec.slice __opcode 0 5)
        let Rn :=
          (BitVec.slice __opcode 5 5)
        let D :=
          (BitVec.slice __opcode 12 1)
        (decode_aese_advsimd_aarch64_instrs_vector_crypto_aes_round
          Rd Rn D)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b0100111000101000011110#22 : (BitVec 22))) : Bool) : Bool), 38, (do
        let Rd :=
          (BitVec.slice __opcode 0
            5)
        let Rn :=
          (BitVec.slice __opcode 5
            5)
        let D :=
          (BitVec.slice __opcode
            12 1)
        (decode_aesimc_advsimd_aarch64_instrs_vector_crypto_aes_mix
          Rd Rn D)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b0100111000101000011010#22 : (BitVec 22))) : Bool) : Bool), 39, (do
        let Rd :=
          (BitVec.slice
            __opcode 0 5)
        let Rn :=
          (BitVec.slice
            __opcode 5 5)
        let D :=
          (BitVec.slice
            __opcode 12 1)
        (decode_aesmc_advsimd_aarch64_instrs_vector_crypto_aes_mix
          Rd Rn D)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 29 21)) == (0b001110001#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000111#6 : (BitVec 6))))) : Bool) : Bool), 44, (do
        let Rd :=
          (BitVec.slice
            __opcode 0 5)
        let Rn :=
          (BitVec.slice
            __opcode 5 5)
        let Rm :=
          (BitVec.slice
            __opcode 16 5)
        let size :=
          (BitVec.slice
            __opcode 22 2)
        let Q :=
          (BitVec.slice
            __opcode 30 1)
        (decode_and_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr
          Rd Rn Rm size Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 29 21)) == (0b001110011#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000111#6 : (BitVec 6))))) : Bool) : Bool), 45, (do
        let Rd :=
          (BitVec.slice
            __opcode 0
            5)
        let Rn :=
          (BitVec.slice
            __opcode 5
            5)
        let Rm :=
          (BitVec.slice
            __opcode
            16 5)
        let size :=
          (BitVec.slice
            __opcode
            22 2)
        let Q :=
          (BitVec.slice
            __opcode
            30 1)
        (decode_bic_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr
          Rd Rn Rm
          size Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 29 21)) == (0b001110111#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000111#6 : (BitVec 6))))) : Bool) : Bool), 46, (do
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
        let size :=
          (BitVec.slice
            __opcode
            22 2)
        let Q :=
          (BitVec.slice
            __opcode
            30 1)
        (decode_orn_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr
          Rd Rn Rm
          size Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 29 21)) == (0b001110101#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000111#6 : (BitVec 6))))) : Bool) : Bool), 47, (do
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
        (decode_orr_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr
          Rd
          Rn
          Rm
          size
          Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11001110001#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1)))) : Bool) : Bool), 71, (do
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
        (decode_bcax_advsimd_aarch64_instrs_vector_crypto_sha3_bcax
          Rd
          Rn
          Ra
          Rm)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b0001111001100011010000#22 : (BitVec 22))) : Bool) : Bool), 72, (do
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
        (decode_bfcvt_float_aarch64_instrs_vector_cvt_bf16_scalar (real := real)
          Rd
          Rn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 20) (Sail.BitVec.extractLsb __opcode 29 10)) == (0x3A85A#20 : (BitVec 20)))) : Bool) : Bool), 73, (do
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
        let Q :=
          (BitVec.slice
            __opcode
            30
            1)
        (decode_bfcvtn_advsimd_aarch64_instrs_vector_cvt_bf16_vector (real := real)
          Rd
          Rn
          Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 29 22)) == (0x3D#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0xF#4 : (BitVec 4))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 10 10)) == (0#1 : (BitVec 1)))))) : Bool) : Bool), 74, (do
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
        let H :=
          (BitVec.slice
            __opcode
            11
            1)
        let Rm :=
          (BitVec.slice
            __opcode
            16
            4)
        let M :=
          (BitVec.slice
            __opcode
            20
            1)
        let L :=
          (BitVec.slice
            __opcode
            21
            1)
        let Q :=
          (BitVec.slice
            __opcode
            30
            1)
        (decode_bfdot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_bfdot (real := real)
          Rd
          Rn
          H
          Rm
          M
          L
          Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 29 21)) == (0b101110010#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111111#6 : (BitVec 6))))) : Bool) : Bool), 75, (do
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
        let Q :=
          (BitVec.slice
            __opcode
            30
            1)
        (decode_bfdot_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_bfdot (real := real)
          Rd
          Rn
          Rm
          Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 29 22)) == (0x3F#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0xF#4 : (BitVec 4))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 10 10)) == (0#1 : (BitVec 1)))))) : Bool) : Bool), 79, (do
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
        let H :=
          (BitVec.slice
            __opcode
            11
            1)
        let Rm :=
          (BitVec.slice
            __opcode
            16
            4)
        let M :=
          (BitVec.slice
            __opcode
            20
            1)
        let L :=
          (BitVec.slice
            __opcode
            21
            1)
        let Q :=
          (BitVec.slice
            __opcode
            30
            1)
        (decode_bfmlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_bf16_long (real := real)
          Rd
          Rn
          H
          Rm
          M
          L
          Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 29 21)) == (0b101110110#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111111#6 : (BitVec 6))))) : Bool) : Bool), 80, (do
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
        let Q :=
          (BitVec.slice
            __opcode
            30
            1)
        (decode_bfmlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_acc_bf16_long (real := real)
          Rd
          Rn
          Rm
          Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01101110010#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111011#6 : (BitVec 6)))) : Bool) : Bool), 81, (do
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
        (decode_bfmmla_advsimd_aarch64_instrs_vector_bfmmla (real := real)
          Rd
          Rn
          Rm)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 29 19)) == (0b10111100000#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b101#3 : (BitVec 3))))) : Bool) : Bool), 82, (do
        let Rd :=
          (BitVec.slice
            __opcode
            0
            5)
        let h :=
          (BitVec.slice
            __opcode
            5
            1)
        let g :=
          (BitVec.slice
            __opcode
            6
            1)
        let f :=
          (BitVec.slice
            __opcode
            7
            1)
        let e :=
          (BitVec.slice
            __opcode
            8
            1)
        let d :=
          (BitVec.slice
            __opcode
            9
            1)
        let cmode :=
          (BitVec.slice
            __opcode
            12
            4)
        let c :=
          (BitVec.slice
            __opcode
            16
            1)
        let b :=
          (BitVec.slice
            __opcode
            17
            1)
        let a :=
          (BitVec.slice
            __opcode
            18
            1)
        let op :=
          (BitVec.slice
            __opcode
            29
            1)
        let Q :=
          (BitVec.slice
            __opcode
            30
            1)
        (decode_bic_advsimd_imm_aarch64_instrs_vector_logical
          Rd
          h
          g
          f
          e
          d
          cmode
          c
          b
          a
          op
          Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 10) (Sail.BitVec.extractLsb __opcode 28 19)) == (0b0111100000#10 : (BitVec 10))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b01#2 : (BitVec 2))))) : Bool) : Bool), 83, (do
        let Rd :=
          (BitVec.slice
            __opcode
            0
            5)
        let h :=
          (BitVec.slice
            __opcode
            5
            1)
        let g :=
          (BitVec.slice
            __opcode
            6
            1)
        let f :=
          (BitVec.slice
            __opcode
            7
            1)
        let e :=
          (BitVec.slice
            __opcode
            8
            1)
        let d :=
          (BitVec.slice
            __opcode
            9
            1)
        let cmode :=
          (BitVec.slice
            __opcode
            12
            4)
        let c :=
          (BitVec.slice
            __opcode
            16
            1)
        let b :=
          (BitVec.slice
            __opcode
            17
            1)
        let a :=
          (BitVec.slice
            __opcode
            18
            1)
        let op :=
          (BitVec.slice
            __opcode
            29
            1)
        let Q :=
          (BitVec.slice
            __opcode
            30
            1)
        (decode_movi_advsimd_aarch64_instrs_vector_logical
          Rd
          h
          g
          f
          e
          d
          cmode
          c
          b
          a
          op
          Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 29 19)) == (0b10111100000#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b01#2 : (BitVec 2))))) : Bool) : Bool), 84, (do
        let Rd :=
          (BitVec.slice
            __opcode
            0
            5)
        let h :=
          (BitVec.slice
            __opcode
            5
            1)
        let g :=
          (BitVec.slice
            __opcode
            6
            1)
        let f :=
          (BitVec.slice
            __opcode
            7
            1)
        let e :=
          (BitVec.slice
            __opcode
            8
            1)
        let d :=
          (BitVec.slice
            __opcode
            9
            1)
        let cmode :=
          (BitVec.slice
            __opcode
            12
            4)
        let c :=
          (BitVec.slice
            __opcode
            16
            1)
        let b :=
          (BitVec.slice
            __opcode
            17
            1)
        let a :=
          (BitVec.slice
            __opcode
            18
            1)
        let op :=
          (BitVec.slice
            __opcode
            29
            1)
        let Q :=
          (BitVec.slice
            __opcode
            30
            1)
        (decode_mvni_advsimd_aarch64_instrs_vector_logical
          Rd
          h
          g
          f
          e
          d
          cmode
          c
          b
          a
          op
          Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 29 19)) == (0b00111100000#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b101#3 : (BitVec 3))))) : Bool) : Bool), 85, (do
        let Rd :=
          (BitVec.slice
            __opcode
            0
            5)
        let h :=
          (BitVec.slice
            __opcode
            5
            1)
        let g :=
          (BitVec.slice
            __opcode
            6
            1)
        let f :=
          (BitVec.slice
            __opcode
            7
            1)
        let e :=
          (BitVec.slice
            __opcode
            8
            1)
        let d :=
          (BitVec.slice
            __opcode
            9
            1)
        let cmode :=
          (BitVec.slice
            __opcode
            12
            4)
        let c :=
          (BitVec.slice
            __opcode
            16
            1)
        let b :=
          (BitVec.slice
            __opcode
            17
            1)
        let a :=
          (BitVec.slice
            __opcode
            18
            1)
        let op :=
          (BitVec.slice
            __opcode
            29
            1)
        let Q :=
          (BitVec.slice
            __opcode
            30
            1)
        (decode_orr_advsimd_imm_aarch64_instrs_vector_logical
          Rd
          h
          g
          f
          e
          d
          cmode
          c
          b
          a
          op
          Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 29 21)) == (0b101110111#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000111#6 : (BitVec 6))))) : Bool) : Bool), 86, (do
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
        let opc2 :=
          (BitVec.slice
            __opcode
            22
            2)
        let Q :=
          (BitVec.slice
            __opcode
            30
            1)
        (decode_bif_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor
          Rd
          Rn
          Rm
          opc2
          Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 29 21)) == (0b101110101#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000111#6 : (BitVec 6))))) : Bool) : Bool), 87, (do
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
        let opc2 :=
          (BitVec.slice
            __opcode
            22
            2)
        let Q :=
          (BitVec.slice
            __opcode
            30
            1)
        (decode_bit_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor
          Rd
          Rn
          Rm
          opc2
          Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 29 21)) == (0b101110011#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000111#6 : (BitVec 6))))) : Bool) : Bool), 88, (do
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
        let opc2 :=
          (BitVec.slice
            __opcode
            22
            2)
        let Q :=
          (BitVec.slice
            __opcode
            30
            1)
        (decode_bsl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor
          Rd
          Rn
          Rm
          opc2
          Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 29 21)) == (0b101110001#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000111#6 : (BitVec 6))))) : Bool) : Bool), 89, (do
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
        let opc2 :=
          (BitVec.slice
            __opcode
            22
            2)
        let Q :=
          (BitVec.slice
            __opcode
            30
            1)
        (decode_eor_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor
          Rd
          Rn
          Rm
          opc2
          Q)
        (pure false))⟩ ]

end
end IsaWitness.Std.Cycle.RegistryV2.Model
