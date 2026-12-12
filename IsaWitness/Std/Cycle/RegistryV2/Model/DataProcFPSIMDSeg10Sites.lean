/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Site
public import ArmFull.Fn.M1117

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.exception

def dataProcFPSIMDSeg10Sites (__opcode : BitVec 32) : List (Site Bool) := [
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b101110#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b100101#6 : (BitVec 6)))))) : Bool) : Bool), 784, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let Rm := (BitVec.slice __opcode 16 5)
        let size := (BitVec.slice __opcode 22 2)
        let U := (BitVec.slice __opcode 29 1)
        let Q := (BitVec.slice __opcode 30 1)
        (decode_udot_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_dotp Rd Rn Rm
          size U Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b001111#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0xE#4 : (BitVec 4))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 10 10)) == (0#1 : (BitVec 1)))))) : Bool) : Bool), 785, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let H := (BitVec.slice __opcode 11 1)
        let Rm := (BitVec.slice __opcode 16 4)
        let M := (BitVec.slice __opcode 20 1)
        let L := (BitVec.slice __opcode 21 1)
        let size := (BitVec.slice __opcode 22 2)
        let U := (BitVec.slice __opcode 29 1)
        let Q := (BitVec.slice __opcode 30 1)
        (decode_sdot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_dotp Rd Rn H Rm M
          L size U Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b101111#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0xE#4 : (BitVec 4))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 10 10)) == (0#1 : (BitVec 1)))))) : Bool) : Bool), 786, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let H := (BitVec.slice __opcode 11 1)
        let Rm := (BitVec.slice __opcode 16 4)
        let M := (BitVec.slice __opcode 20 1)
        let L := (BitVec.slice __opcode 21 1)
        let size := (BitVec.slice __opcode 22 2)
        let U := (BitVec.slice __opcode 29 1)
        let Q := (BitVec.slice __opcode 30 1)
        (decode_udot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_dotp Rd Rn H
          Rm M L size U Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01011110000#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000000#6 : (BitVec 6)))) : Bool) : Bool), 796, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let Rm := (BitVec.slice __opcode 16 5)
        (decode_sha1c_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_hash_choose Rd Rn
          Rm)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b0101111000101000000010#22 : (BitVec 22))) : Bool) : Bool), 797, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        (decode_sha1h_advsimd_aarch64_instrs_vector_crypto_sha2op_sha1_hash Rd Rn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01011110000#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001000#6 : (BitVec 6)))) : Bool) : Bool), 798, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let Rm := (BitVec.slice __opcode 16 5)
        (decode_sha1m_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_hash_majority
          Rd Rn Rm)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01011110000#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000100#6 : (BitVec 6)))) : Bool) : Bool), 799, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let Rm := (BitVec.slice __opcode 16 5)
        (decode_sha1p_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_hash_parity
          Rd Rn Rm)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01011110000#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001100#6 : (BitVec 6)))) : Bool) : Bool), 800, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let Rm := (BitVec.slice __opcode 16 5)
        (decode_sha1su0_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_sched0
          Rd Rn Rm)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b0101111000101000000110#22 : (BitVec 22))) : Bool) : Bool), 801, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        (decode_sha1su1_advsimd_aarch64_instrs_vector_crypto_sha2op_sha1_sched1
          Rd Rn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01011110000#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b010000#6 : (BitVec 6)))) : Bool) : Bool), 802, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let P := (BitVec.slice __opcode 12 1)
        let Rm := (BitVec.slice __opcode 16 5)
        (decode_sha256h_advsimd_aarch64_instrs_vector_crypto_sha3op_sha256_hash
          Rd Rn P Rm)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01011110000#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b010100#6 : (BitVec 6)))) : Bool) : Bool), 803, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let P := (BitVec.slice __opcode 12 1)
        let Rm := (BitVec.slice __opcode 16 5)
        (decode_sha256h2_advsimd_aarch64_instrs_vector_crypto_sha3op_sha256_hash
          Rd Rn P Rm)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b0101111000101000001010#22 : (BitVec 22))) : Bool) : Bool), 804, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        (decode_sha256su0_advsimd_aarch64_instrs_vector_crypto_sha2op_sha256_sched0
          Rd Rn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01011110000#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b011000#6 : (BitVec 6)))) : Bool) : Bool), 805, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let Rm := (BitVec.slice __opcode 16 5)
        (decode_sha256su1_advsimd_aarch64_instrs_vector_crypto_sha3op_sha256_sched1
          Rd Rn Rm)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11001110011#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b100000#6 : (BitVec 6)))) : Bool) : Bool), 806, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let Rm := (BitVec.slice __opcode 16 5)
        (decode_sha512h_advsimd_aarch64_instrs_vector_crypto_sha512_sha512h
          Rd Rn Rm)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11001110011#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b100001#6 : (BitVec 6)))) : Bool) : Bool), 807, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let Rm := (BitVec.slice __opcode 16 5)
        (decode_sha512h2_advsimd_aarch64_instrs_vector_crypto_sha512_sha512h2
          Rd Rn Rm)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b1100111011000000100000#22 : (BitVec 22))) : Bool) : Bool), 808, (do
        let Rd :=
          (BitVec.slice __opcode 0 5)
        let Rn :=
          (BitVec.slice __opcode 5 5)
        (decode_sha512su0_advsimd_aarch64_instrs_vector_crypto_sha512_sha512su0
          Rd Rn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11001110011#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b100010#6 : (BitVec 6)))) : Bool) : Bool), 809, (do
        let Rd :=
          (BitVec.slice __opcode 0 5)
        let Rn :=
          (BitVec.slice __opcode 5 5)
        let Rm :=
          (BitVec.slice __opcode 16 5)
        (decode_sha512su1_advsimd_aarch64_instrs_vector_crypto_sha512_sha512su1
          Rd Rn Rm)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b001110#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000001#6 : (BitVec 6)))))) : Bool) : Bool), 810, (do
        let Rd :=
          (BitVec.slice __opcode 0
            5)
        let Rn :=
          (BitVec.slice __opcode 5
            5)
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
        (decode_shadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_truncating
          Rd Rn Rm size U Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b101110#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000001#6 : (BitVec 6)))))) : Bool) : Bool), 811, (do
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
        let U :=
          (BitVec.slice
            __opcode 29 1)
        let Q :=
          (BitVec.slice
            __opcode 30 1)
        (decode_uhadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_truncating
          Rd Rn Rm size U Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b010111110#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b010101#6 : (BitVec 6)))) : Bool) : Bool), 812, (do
        let Rd :=
          (BitVec.slice
            __opcode 0 5)
        let Rn :=
          (BitVec.slice
            __opcode 5 5)
        let immb :=
          (BitVec.slice
            __opcode 16 3)
        let immh :=
          (BitVec.slice
            __opcode 19 4)
        (decode_shl_advsimd_aarch64_instrs_vector_shift_left_sisd
          Rd Rn immb immh)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 29 23)) == (0b0011110#7 : (BitVec 7))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b010101#6 : (BitVec 6))))) : Bool) : Bool), 813, (do
        let Rd :=
          (BitVec.slice
            __opcode 0
            5)
        let Rn :=
          (BitVec.slice
            __opcode 5
            5)
        let immb :=
          (BitVec.slice
            __opcode
            16 3)
        let immh :=
          (BitVec.slice
            __opcode
            19 4)
        let Q :=
          (BitVec.slice
            __opcode
            30 1)
        (decode_shl_advsimd_aarch64_instrs_vector_shift_left_simd
          Rd Rn immb
          immh Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b101110#6 : (BitVec 6))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0x84E#12 : (BitVec 12))))) : Bool) : Bool), 814, (do
        let Rd :=
          (BitVec.slice
            __opcode
            0 5)
        let Rn :=
          (BitVec.slice
            __opcode
            5 5)
        let size :=
          (BitVec.slice
            __opcode
            22 2)
        let Q :=
          (BitVec.slice
            __opcode
            30 1)
        (decode_shll_advsimd_aarch64_instrs_vector_arithmetic_unary_shift
          Rd Rn
          size Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b001110#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001001#6 : (BitVec 6)))))) : Bool) : Bool), 815, (do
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
        (decode_shsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_int
          Rd
          Rn
          Rm
          size
          U Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b101110#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001001#6 : (BitVec 6)))))) : Bool) : Bool), 816, (do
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
        (decode_uhsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_int
          Rd
          Rn
          Rm
          size
          U
          Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b011111110#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b010101#6 : (BitVec 6)))) : Bool) : Bool), 817, (do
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
        let immb :=
          (BitVec.slice
            __opcode
            16
            3)
        let immh :=
          (BitVec.slice
            __opcode
            19
            4)
        (decode_sli_advsimd_aarch64_instrs_vector_shift_left_insert_sisd
          Rd
          Rn
          immb
          immh)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 29 23)) == (0b1011110#7 : (BitVec 7))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b010101#6 : (BitVec 6))))) : Bool) : Bool), 818, (do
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
        let immb :=
          (BitVec.slice
            __opcode
            16
            3)
        let immh :=
          (BitVec.slice
            __opcode
            19
            4)
        let Q :=
          (BitVec.slice
            __opcode
            30
            1)
        (decode_sli_advsimd_aarch64_instrs_vector_shift_left_insert_simd
          Rd
          Rn
          immb
          immh
          Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11001110011#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b110000#6 : (BitVec 6)))) : Bool) : Bool), 819, (do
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
        (decode_sm3partw1_advsimd_aarch64_instrs_vector_crypto_sm3_sm3partw1
          Rd
          Rn
          Rm)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11001110011#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b110001#6 : (BitVec 6)))) : Bool) : Bool), 820, (do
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
        (decode_sm3partw2_advsimd_aarch64_instrs_vector_crypto_sm3_sm3partw2
          Rd
          Rn
          Rm)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11001110010#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1)))) : Bool) : Bool), 821, (do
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
        (decode_sm3ss1_advsimd_aarch64_instrs_vector_crypto_sm3_sm3ss1
          Rd
          Rn
          Ra
          Rm)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11001110010#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 15 14)) == (0b10#2 : (BitVec 2))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b00#2 : (BitVec 2))))) : Bool) : Bool), 822, (do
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
        let imm2 :=
          (BitVec.slice
            __opcode
            12
            2)
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
        (decode_sm3tt1a_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt1a
          Rd
          Rn
          imm2
          Rm)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11001110010#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 15 14)) == (0b10#2 : (BitVec 2))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b01#2 : (BitVec 2))))) : Bool) : Bool), 823, (do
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
        let imm2 :=
          (BitVec.slice
            __opcode
            12
            2)
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
        (decode_sm3tt1b_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt1b
          Rd
          Rn
          imm2
          Rm)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11001110010#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 15 14)) == (0b10#2 : (BitVec 2))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b10#2 : (BitVec 2))))) : Bool) : Bool), 824, (do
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
        let imm2 :=
          (BitVec.slice
            __opcode
            12
            2)
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
        (decode_sm3tt2a_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt2a
          Rd
          Rn
          imm2
          Rm)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11001110010#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 15 14)) == (0b10#2 : (BitVec 2))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b11#2 : (BitVec 2))))) : Bool) : Bool), 825, (do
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
        let imm2 :=
          (BitVec.slice
            __opcode
            12
            2)
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
        (decode_sm3tt2b_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt2b
          Rd
          Rn
          imm2
          Rm)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b1100111011000000100001#22 : (BitVec 22))) : Bool) : Bool), 826, (do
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
        (decode_sm4e_advsimd_aarch64_instrs_vector_crypto_sm4_sm4enc
          Rd
          Rn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11001110011#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b110010#6 : (BitVec 6)))) : Bool) : Bool), 827, (do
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
        (decode_sm4ekey_advsimd_aarch64_instrs_vector_crypto_sm4_sm4enckey
          Rd
          Rn
          Rm)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b001110#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b011001#6 : (BitVec 6)))))) : Bool) : Bool), 834, (do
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
        let o1 :=
          (BitVec.slice
            __opcode
            11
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
        (decode_smax_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single
          Rd
          Rn
          o1
          Rm
          size
          U
          Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b001110#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b011011#6 : (BitVec 6)))))) : Bool) : Bool), 835, (do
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
        let o1 :=
          (BitVec.slice
            __opcode
            11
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
        (decode_smin_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single
          Rd
          Rn
          o1
          Rm
          size
          U
          Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b101110#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b011001#6 : (BitVec 6)))))) : Bool) : Bool), 836, (do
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
        let o1 :=
          (BitVec.slice
            __opcode
            11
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
        (decode_umax_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single
          Rd
          Rn
          o1
          Rm
          size
          U
          Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b101110#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b011011#6 : (BitVec 6)))))) : Bool) : Bool), 837, (do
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
        let o1 :=
          (BitVec.slice
            __opcode
            11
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
        (decode_umin_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single
          Rd
          Rn
          o1
          Rm
          size
          U
          Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b001110#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b101001#6 : (BitVec 6)))))) : Bool) : Bool), 838, (do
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
        let o1 :=
          (BitVec.slice
            __opcode
            11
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
        (decode_smaxp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair
          Rd
          Rn
          o1
          Rm
          size
          U
          Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b001110#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b101011#6 : (BitVec 6)))))) : Bool) : Bool), 839, (do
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
        let o1 :=
          (BitVec.slice
            __opcode
            11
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
        (decode_sminp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair
          Rd
          Rn
          o1
          Rm
          size
          U
          Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b101110#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b101001#6 : (BitVec 6)))))) : Bool) : Bool), 840, (do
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
        let o1 :=
          (BitVec.slice
            __opcode
            11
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
        (decode_umaxp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair
          Rd
          Rn
          o1
          Rm
          size
          U
          Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b101110#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b101011#6 : (BitVec 6)))))) : Bool) : Bool), 841, (do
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
        let o1 :=
          (BitVec.slice
            __opcode
            11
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
        (decode_uminp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair
          Rd
          Rn
          o1
          Rm
          size
          U
          Q)
        (pure false))⟩ ]

end
end IsaWitness.Std.Cycle.RegistryV2.Model
