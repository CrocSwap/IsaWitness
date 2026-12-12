/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Site
public import ArmFull.Fn.M1121

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.exception

def dataProcFPSIMDSeg14Sites (real : Type) [SailReal real] (__opcode : BitVec 32) : List (Site Bool) := [
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 29 23)) == (0b1011110#7 : (BitVec 7))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b010001#6 : (BitVec 6))))) : Bool) : Bool), 950, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let immb := (BitVec.slice __opcode 16 3)
        let immh := (BitVec.slice __opcode 19 4)
        let Q := (BitVec.slice __opcode 30 1)
        (decode_sri_advsimd_aarch64_instrs_vector_shift_right_insert_simd Rd Rn immb immh Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b010111110#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001001#6 : (BitVec 6)))) : Bool) : Bool), 951, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let o0 := (BitVec.slice __opcode 12 1)
        let o1 := (BitVec.slice __opcode 13 1)
        let immb := (BitVec.slice __opcode 16 3)
        let immh := (BitVec.slice __opcode 19 4)
        let U := (BitVec.slice __opcode 29 1)
        (decode_srshr_advsimd_aarch64_instrs_vector_shift_right_sisd Rd Rn o0 o1 immb immh U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 29 23)) == (0b0011110#7 : (BitVec 7))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001001#6 : (BitVec 6))))) : Bool) : Bool), 952, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let o0 := (BitVec.slice __opcode 12 1)
        let o1 := (BitVec.slice __opcode 13 1)
        let immb := (BitVec.slice __opcode 16 3)
        let immh := (BitVec.slice __opcode 19 4)
        let U := (BitVec.slice __opcode 29 1)
        let Q := (BitVec.slice __opcode 30 1)
        (decode_srshr_advsimd_aarch64_instrs_vector_shift_right_simd Rd Rn o0 o1 immb immh U Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b010111110#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001101#6 : (BitVec 6)))) : Bool) : Bool), 953, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let o0 := (BitVec.slice __opcode 12 1)
        let o1 := (BitVec.slice __opcode 13 1)
        let immb := (BitVec.slice __opcode 16 3)
        let immh := (BitVec.slice __opcode 19 4)
        let U := (BitVec.slice __opcode 29 1)
        (decode_srsra_advsimd_aarch64_instrs_vector_shift_right_sisd Rd Rn o0 o1 immb immh
          U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 29 23)) == (0b0011110#7 : (BitVec 7))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001101#6 : (BitVec 6))))) : Bool) : Bool), 954, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let o0 := (BitVec.slice __opcode 12 1)
        let o1 := (BitVec.slice __opcode 13 1)
        let immb := (BitVec.slice __opcode 16 3)
        let immh := (BitVec.slice __opcode 19 4)
        let U := (BitVec.slice __opcode 29 1)
        let Q := (BitVec.slice __opcode 30 1)
        (decode_srsra_advsimd_aarch64_instrs_vector_shift_right_simd Rd Rn o0 o1 immb
          immh U Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b010111110#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000001#6 : (BitVec 6)))) : Bool) : Bool), 955, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let o0 := (BitVec.slice __opcode 12 1)
        let o1 := (BitVec.slice __opcode 13 1)
        let immb := (BitVec.slice __opcode 16 3)
        let immh := (BitVec.slice __opcode 19 4)
        let U := (BitVec.slice __opcode 29 1)
        (decode_sshr_advsimd_aarch64_instrs_vector_shift_right_sisd Rd Rn o0 o1
          immb immh U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 29 23)) == (0b0011110#7 : (BitVec 7))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000001#6 : (BitVec 6))))) : Bool) : Bool), 956, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let o0 := (BitVec.slice __opcode 12 1)
        let o1 := (BitVec.slice __opcode 13 1)
        let immb := (BitVec.slice __opcode 16 3)
        let immh := (BitVec.slice __opcode 19 4)
        let U := (BitVec.slice __opcode 29 1)
        let Q := (BitVec.slice __opcode 30 1)
        (decode_sshr_advsimd_aarch64_instrs_vector_shift_right_simd Rd Rn o0
          o1 immb immh U Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b010111110#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000101#6 : (BitVec 6)))) : Bool) : Bool), 957, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let o0 := (BitVec.slice __opcode 12 1)
        let o1 := (BitVec.slice __opcode 13 1)
        let immb := (BitVec.slice __opcode 16 3)
        let immh := (BitVec.slice __opcode 19 4)
        let U := (BitVec.slice __opcode 29 1)
        (decode_ssra_advsimd_aarch64_instrs_vector_shift_right_sisd Rd Rn
          o0 o1 immb immh U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 29 23)) == (0b0011110#7 : (BitVec 7))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000101#6 : (BitVec 6))))) : Bool) : Bool), 958, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let o0 := (BitVec.slice __opcode 12 1)
        let o1 := (BitVec.slice __opcode 13 1)
        let immb := (BitVec.slice __opcode 16 3)
        let immh := (BitVec.slice __opcode 19 4)
        let U := (BitVec.slice __opcode 29 1)
        let Q := (BitVec.slice __opcode 30 1)
        (decode_ssra_advsimd_aarch64_instrs_vector_shift_right_simd Rd
          Rn o0 o1 immb immh U Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b011111110#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001001#6 : (BitVec 6)))) : Bool) : Bool), 959, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let o0 := (BitVec.slice __opcode 12 1)
        let o1 := (BitVec.slice __opcode 13 1)
        let immb := (BitVec.slice __opcode 16 3)
        let immh := (BitVec.slice __opcode 19 4)
        let U := (BitVec.slice __opcode 29 1)
        (decode_urshr_advsimd_aarch64_instrs_vector_shift_right_sisd
          Rd Rn o0 o1 immb immh U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 29 23)) == (0b1011110#7 : (BitVec 7))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001001#6 : (BitVec 6))))) : Bool) : Bool), 960, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let o0 := (BitVec.slice __opcode 12 1)
        let o1 := (BitVec.slice __opcode 13 1)
        let immb := (BitVec.slice __opcode 16 3)
        let immh := (BitVec.slice __opcode 19 4)
        let U := (BitVec.slice __opcode 29 1)
        let Q := (BitVec.slice __opcode 30 1)
        (decode_urshr_advsimd_aarch64_instrs_vector_shift_right_simd
          Rd Rn o0 o1 immb immh U Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b011111110#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001101#6 : (BitVec 6)))) : Bool) : Bool), 961, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let o0 := (BitVec.slice __opcode 12 1)
        let o1 := (BitVec.slice __opcode 13 1)
        let immb := (BitVec.slice __opcode 16 3)
        let immh := (BitVec.slice __opcode 19 4)
        let U := (BitVec.slice __opcode 29 1)
        (decode_ursra_advsimd_aarch64_instrs_vector_shift_right_sisd
          Rd Rn o0 o1 immb immh U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 29 23)) == (0b1011110#7 : (BitVec 7))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001101#6 : (BitVec 6))))) : Bool) : Bool), 962, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let o0 := (BitVec.slice __opcode 12 1)
        let o1 := (BitVec.slice __opcode 13 1)
        let immb := (BitVec.slice __opcode 16 3)
        let immh := (BitVec.slice __opcode 19 4)
        let U := (BitVec.slice __opcode 29 1)
        let Q := (BitVec.slice __opcode 30 1)
        (decode_ursra_advsimd_aarch64_instrs_vector_shift_right_simd
          Rd Rn o0 o1 immb immh U Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b011111110#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000001#6 : (BitVec 6)))) : Bool) : Bool), 963, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let o0 := (BitVec.slice __opcode 12 1)
        let o1 := (BitVec.slice __opcode 13 1)
        let immb := (BitVec.slice __opcode 16 3)
        let immh := (BitVec.slice __opcode 19 4)
        let U := (BitVec.slice __opcode 29 1)
        (decode_ushr_advsimd_aarch64_instrs_vector_shift_right_sisd
          Rd Rn o0 o1 immb immh U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 29 23)) == (0b1011110#7 : (BitVec 7))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000001#6 : (BitVec 6))))) : Bool) : Bool), 964, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let o0 := (BitVec.slice __opcode 12 1)
        let o1 := (BitVec.slice __opcode 13 1)
        let immb :=
          (BitVec.slice __opcode 16 3)
        let immh :=
          (BitVec.slice __opcode 19 4)
        let U := (BitVec.slice __opcode 29 1)
        let Q := (BitVec.slice __opcode 30 1)
        (decode_ushr_advsimd_aarch64_instrs_vector_shift_right_simd
          Rd Rn o0 o1 immb immh U Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b011111110#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000101#6 : (BitVec 6)))) : Bool) : Bool), 965, (do
        let Rd :=
          (BitVec.slice __opcode 0 5)
        let Rn :=
          (BitVec.slice __opcode 5 5)
        let o0 :=
          (BitVec.slice __opcode 12 1)
        let o1 :=
          (BitVec.slice __opcode 13 1)
        let immb :=
          (BitVec.slice __opcode 16 3)
        let immh :=
          (BitVec.slice __opcode 19 4)
        let U :=
          (BitVec.slice __opcode 29 1)
        (decode_usra_advsimd_aarch64_instrs_vector_shift_right_sisd
          Rd Rn o0 o1 immb immh U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 29 23)) == (0b1011110#7 : (BitVec 7))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000101#6 : (BitVec 6))))) : Bool) : Bool), 966, (do
        let Rd :=
          (BitVec.slice __opcode 0 5)
        let Rn :=
          (BitVec.slice __opcode 5 5)
        let o0 :=
          (BitVec.slice __opcode 12 1)
        let o1 :=
          (BitVec.slice __opcode 13 1)
        let immb :=
          (BitVec.slice __opcode 16 3)
        let immh :=
          (BitVec.slice __opcode 19 4)
        let U :=
          (BitVec.slice __opcode 29 1)
        let Q :=
          (BitVec.slice __opcode 30 1)
        (decode_usra_advsimd_aarch64_instrs_vector_shift_right_simd
          Rd Rn o0 o1 immb immh U Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 29 23)) == (0b0011110#7 : (BitVec 7))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b101001#6 : (BitVec 6))))) : Bool) : Bool), 967, (do
        let Rd :=
          (BitVec.slice __opcode 0
            5)
        let Rn :=
          (BitVec.slice __opcode 5
            5)
        let immb :=
          (BitVec.slice __opcode
            16 3)
        let immh :=
          (BitVec.slice __opcode
            19 4)
        let U :=
          (BitVec.slice __opcode
            29 1)
        let Q :=
          (BitVec.slice __opcode
            30 1)
        (decode_sshll_advsimd_aarch64_instrs_vector_shift_left_long
          Rd Rn immb immh U Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 29 23)) == (0b1011110#7 : (BitVec 7))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b101001#6 : (BitVec 6))))) : Bool) : Bool), 968, (do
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
        let U :=
          (BitVec.slice
            __opcode 29 1)
        let Q :=
          (BitVec.slice
            __opcode 30 1)
        (decode_ushll_advsimd_aarch64_instrs_vector_shift_left_long
          Rd Rn immb immh U Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 29 22)) == (0x3C#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0xF#4 : (BitVec 4))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 10 10)) == (0#1 : (BitVec 1)))))) : Bool) : Bool), 993, (do
        let Rd :=
          (BitVec.slice
            __opcode 0 5)
        let Rn :=
          (BitVec.slice
            __opcode 5 5)
        let H :=
          (BitVec.slice
            __opcode 11 1)
        let Rm :=
          (BitVec.slice
            __opcode 16 4)
        let M :=
          (BitVec.slice
            __opcode 20 1)
        let L :=
          (BitVec.slice
            __opcode 21 1)
        let US :=
          (BitVec.slice
            __opcode 23 1)
        let Q :=
          (BitVec.slice
            __opcode 30 1)
        (decode_sudot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mat_mul_int_dotp
          Rd Rn H Rm M L
          US Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 29 22)) == (0x3E#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0xF#4 : (BitVec 4))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 10 10)) == (0#1 : (BitVec 1)))))) : Bool) : Bool), 994, (do
        let Rd :=
          (BitVec.slice
            __opcode 0
            5)
        let Rn :=
          (BitVec.slice
            __opcode 5
            5)
        let H :=
          (BitVec.slice
            __opcode
            11 1)
        let Rm :=
          (BitVec.slice
            __opcode
            16 4)
        let M :=
          (BitVec.slice
            __opcode
            20 1)
        let L :=
          (BitVec.slice
            __opcode
            21 1)
        let US :=
          (BitVec.slice
            __opcode
            23 1)
        let Q :=
          (BitVec.slice
            __opcode
            30 1)
        (decode_usdot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mat_mul_int_dotp
          Rd Rn H Rm M
          L US Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x5E#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0x80E#12 : (BitVec 12)))) : Bool) : Bool), 995, (do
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
        let U :=
          (BitVec.slice
            __opcode
            29 1)
        (decode_suqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_sisd
          Rd Rn
          size U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b001110#6 : (BitVec 6))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0x80E#12 : (BitVec 12))))) : Bool) : Bool), 996, (do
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
        (decode_suqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_simd
          Rd
          Rn
          size
          U Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x7E#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0x80E#12 : (BitVec 12)))) : Bool) : Bool), 997, (do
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
        let U :=
          (BitVec.slice
            __opcode
            29
            1)
        (decode_usqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_sisd
          Rd
          Rn
          size
          U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b101110#6 : (BitVec 6))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0x80E#12 : (BitVec 12))))) : Bool) : Bool), 998, (do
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
        (decode_usqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_simd
          Rd
          Rn
          size
          U
          Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 29 21)) == (0b001110000#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b000#3 : (BitVec 3)))))) : Bool) : Bool), 1007, (do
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
        let len :=
          (BitVec.slice
            __opcode
            13
            2)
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
        (decode_tbl_advsimd_aarch64_instrs_vector_transfer_vector_table
          Rd
          Rn
          op
          len
          Rm
          Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 29 21)) == (0b001110000#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b100#3 : (BitVec 3)))))) : Bool) : Bool), 1008, (do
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
        let len :=
          (BitVec.slice
            __opcode
            13
            2)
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
        (decode_tbx_advsimd_aarch64_instrs_vector_transfer_vector_table
          Rd
          Rn
          op
          len
          Rm
          Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b001110#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001010#6 : (BitVec 6)))))) : Bool) : Bool), 1013, (do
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
            14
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
        (decode_trn1_advsimd_aarch64_instrs_vector_transfer_vector_permute_transpose
          Rd
          Rn
          op
          Rm
          size
          Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b001110#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b011010#6 : (BitVec 6)))))) : Bool) : Bool), 1014, (do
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
            14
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
        (decode_trn2_advsimd_aarch64_instrs_vector_transfer_vector_permute_transpose
          Rd
          Rn
          op
          Rm
          size
          Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 29 21)) == (0b001110000#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001111#6 : (BitVec 6))))) : Bool) : Bool), 1022, (do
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
        (decode_umov_advsimd_aarch64_instrs_vector_transfer_integer_move_unsigned
          Rd
          Rn
          imm5
          Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 29 23)) == (0b0011101#7 : (BitVec 7))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0x872#12 : (BitVec 12))))) : Bool) : Bool), 1023, (do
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
        let Q :=
          (BitVec.slice
            __opcode
            30
            1)
        (decode_urecpe_advsimd_aarch64_instrs_vector_arithmetic_unary_special_recip_int (real := real)
          Rd
          Rn
          sz
          Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 29 23)) == (0b1011101#7 : (BitVec 7))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0x872#12 : (BitVec 12))))) : Bool) : Bool), 1024, (do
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
        let Q :=
          (BitVec.slice
            __opcode
            30
            1)
        (decode_ursqrte_advsimd_aarch64_instrs_vector_arithmetic_unary_special_sqrt_est_int (real := real)
          Rd
          Rn
          sz
          Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 29 21)) == (0b001110100#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b100111#6 : (BitVec 6))))) : Bool) : Bool), 1025, (do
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
        (decode_usdot_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_usdot
          Rd
          Rn
          Rm
          Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b001110#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000110#6 : (BitVec 6)))))) : Bool) : Bool), 1026, (do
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
            14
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
        (decode_uzp1_advsimd_aarch64_instrs_vector_transfer_vector_permute_unzip
          Rd
          Rn
          op
          Rm
          size
          Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b001110#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b010110#6 : (BitVec 6)))))) : Bool) : Bool), 1027, (do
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
            14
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
        (decode_uzp2_advsimd_aarch64_instrs_vector_transfer_vector_permute_unzip
          Rd
          Rn
          op
          Rm
          size
          Q)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11001110100#11 : (BitVec 11))) : Bool) : Bool), 1031, (do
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
        let imm6 :=
          (BitVec.slice
            __opcode
            10
            6)
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
        (decode_xar_advsimd_aarch64_instrs_vector_crypto_sha3_xar
          Rd
          Rn
          imm6
          Rm)
        (pure false))⟩ ]

end
end IsaWitness.Std.Cycle.RegistryV2.Model
