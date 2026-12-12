/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Site
public import ArmFull.Fn.M1512

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.exception

def dataProcFPSIMDSeg6Sites (real : Type) [SailReal real] (__opcode : BitVec 32) : List (Site Bool) := [
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 20) (Sail.BitVec.extractLsb __opcode 29 10)) == (0x3AC32#20 : (BitVec 20)))) : Bool) : Bool), 375, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let o1 := (BitVec.slice __opcode 23 1)
        let Q := (BitVec.slice __opcode 30 1)
        (decode_fminnmv_advsimd_aarch64_instrs_vector_reduce_fp16_maxnm_simd (real := real) Rd Rn o1 Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 29 23)) == (0b1011101#7 : (BitVec 7))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0xC32#12 : (BitVec 12))))) : Bool) : Bool), 376, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let sz := (BitVec.slice __opcode 22 1)
        let o1 := (BitVec.slice __opcode 23 1)
        let Q := (BitVec.slice __opcode 30 1)
        (decode_fminnmv_advsimd_aarch64_instrs_vector_reduce_fp_maxnm_simd (real := real) Rd Rn sz o1 Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b010111100#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0xC3E#12 : (BitVec 12)))) : Bool) : Bool), 377, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let sz := (BitVec.slice __opcode 22 1)
        let o1 := (BitVec.slice __opcode 23 1)
        (decode_fmaxp_advsimd_pair_aarch64_instrs_vector_reduce_fp16_max_sisd (real := real) Rd Rn sz o1)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b011111100#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0xC3E#12 : (BitVec 12)))) : Bool) : Bool), 378, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let sz := (BitVec.slice __opcode 22 1)
        let o1 := (BitVec.slice __opcode 23 1)
        (decode_fmaxp_advsimd_pair_aarch64_instrs_vector_reduce_fp_max_sisd (real := real) Rd Rn sz o1)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b010111101#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0xC3E#12 : (BitVec 12)))) : Bool) : Bool), 379, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let sz := (BitVec.slice __opcode 22 1)
        let o1 := (BitVec.slice __opcode 23 1)
        (decode_fminp_advsimd_pair_aarch64_instrs_vector_reduce_fp16_max_sisd (real := real) Rd Rn sz
          o1)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b011111101#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0xC3E#12 : (BitVec 12)))) : Bool) : Bool), 380, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let sz := (BitVec.slice __opcode 22 1)
        let o1 := (BitVec.slice __opcode 23 1)
        (decode_fminp_advsimd_pair_aarch64_instrs_vector_reduce_fp_max_sisd (real := real) Rd Rn
          sz o1)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 20) (Sail.BitVec.extractLsb __opcode 29 10)) == (0x38C3E#20 : (BitVec 20)))) : Bool) : Bool), 381, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let o1 := (BitVec.slice __opcode 23 1)
        let Q := (BitVec.slice __opcode 30 1)
        (decode_fmaxv_advsimd_aarch64_instrs_vector_reduce_fp16_max_simd (real := real) Rd Rn
          o1 Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 29 23)) == (0b1011100#7 : (BitVec 7))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0xC3E#12 : (BitVec 12))))) : Bool) : Bool), 382, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let sz := (BitVec.slice __opcode 22 1)
        let o1 := (BitVec.slice __opcode 23 1)
        let Q := (BitVec.slice __opcode 30 1)
        (decode_fmaxv_advsimd_aarch64_instrs_vector_reduce_fp_max_simd (real := real) Rd
          Rn sz o1 Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 20) (Sail.BitVec.extractLsb __opcode 29 10)) == (0x3AC3E#20 : (BitVec 20)))) : Bool) : Bool), 383, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let o1 := (BitVec.slice __opcode 23 1)
        let Q := (BitVec.slice __opcode 30 1)
        (decode_fminv_advsimd_aarch64_instrs_vector_reduce_fp16_max_simd (real := real)
          Rd Rn o1 Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 29 23)) == (0b1011101#7 : (BitVec 7))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0xC3E#12 : (BitVec 12))))) : Bool) : Bool), 384, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let sz := (BitVec.slice __opcode 22 1)
        let o1 := (BitVec.slice __opcode 23 1)
        let Q := (BitVec.slice __opcode 30 1)
        (decode_fminv_advsimd_aarch64_instrs_vector_reduce_fp_max_simd (real := real)
          Rd Rn sz o1 Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 10) (Sail.BitVec.extractLsb __opcode 31 22)) == (0b0101111100#10 : (BitVec 10))) && (((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0x1#4 : (BitVec 4))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 10 10)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 385, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let H := (BitVec.slice __opcode 11 1)
        let o2 := (BitVec.slice __opcode 14 1)
        let Rm := (BitVec.slice __opcode 16 4)
        let M := (BitVec.slice __opcode 20 1)
        let L := (BitVec.slice __opcode 21 1)
        (decode_fmla_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_fp16_sisd (real := real)
          Rd Rn H o2 Rm M L)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b010111111#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0x1#4 : (BitVec 4))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 10 10)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 386, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let H := (BitVec.slice __opcode 11 1)
        let o2 := (BitVec.slice __opcode 14 1)
        let Rm := (BitVec.slice __opcode 16 4)
        let M := (BitVec.slice __opcode 20 1)
        let L := (BitVec.slice __opcode 21 1)
        let sz := (BitVec.slice __opcode 22 1)
        (decode_fmla_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_fp_sisd (real := real)
          Rd Rn H o2 Rm M L sz)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 29 22)) == (0x3C#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0x1#4 : (BitVec 4))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 10 10)) == (0#1 : (BitVec 1)))))) : Bool) : Bool), 387, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let H := (BitVec.slice __opcode 11 1)
        let o2 := (BitVec.slice __opcode 14 1)
        let Rm := (BitVec.slice __opcode 16 4)
        let M := (BitVec.slice __opcode 20 1)
        let L := (BitVec.slice __opcode 21 1)
        let Q := (BitVec.slice __opcode 30 1)
        (decode_fmla_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_fp16_simd (real := real)
          Rd Rn H o2 Rm M L Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 29 23)) == (0b0011111#7 : (BitVec 7))) && (((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0x1#4 : (BitVec 4))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 10 10)) == (0#1 : (BitVec 1)))))) : Bool) : Bool), 388, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let H := (BitVec.slice __opcode 11 1)
        let o2 := (BitVec.slice __opcode 14 1)
        let Rm := (BitVec.slice __opcode 16 4)
        let M := (BitVec.slice __opcode 20 1)
        let L := (BitVec.slice __opcode 21 1)
        let sz := (BitVec.slice __opcode 22 1)
        let Q := (BitVec.slice __opcode 30 1)
        (decode_fmla_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_fp_simd (real := real)
          Rd Rn H o2 Rm M L sz Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 10) (Sail.BitVec.extractLsb __opcode 31 22)) == (0b0101111100#10 : (BitVec 10))) && (((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0x5#4 : (BitVec 4))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 10 10)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 389, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let H := (BitVec.slice __opcode 11 1)
        let o2 := (BitVec.slice __opcode 14 1)
        let Rm := (BitVec.slice __opcode 16 4)
        let M := (BitVec.slice __opcode 20 1)
        let L := (BitVec.slice __opcode 21 1)
        (decode_fmls_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_fp16_sisd (real := real)
          Rd Rn H o2 Rm M L)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b010111111#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0x5#4 : (BitVec 4))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 10 10)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 390, (do
        let Rd :=
          (BitVec.slice __opcode 0 5)
        let Rn :=
          (BitVec.slice __opcode 5 5)
        let H :=
          (BitVec.slice __opcode 11 1)
        let o2 :=
          (BitVec.slice __opcode 14 1)
        let Rm :=
          (BitVec.slice __opcode 16 4)
        let M :=
          (BitVec.slice __opcode 20 1)
        let L :=
          (BitVec.slice __opcode 21 1)
        let sz :=
          (BitVec.slice __opcode 22 1)
        (decode_fmls_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_fp_sisd (real := real)
          Rd Rn H o2 Rm M L sz)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 29 22)) == (0x3C#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0x5#4 : (BitVec 4))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 10 10)) == (0#1 : (BitVec 1)))))) : Bool) : Bool), 391, (do
        let Rd :=
          (BitVec.slice __opcode 0 5)
        let Rn :=
          (BitVec.slice __opcode 5 5)
        let H :=
          (BitVec.slice __opcode 11 1)
        let o2 :=
          (BitVec.slice __opcode 14 1)
        let Rm :=
          (BitVec.slice __opcode 16 4)
        let M :=
          (BitVec.slice __opcode 20 1)
        let L :=
          (BitVec.slice __opcode 21 1)
        let Q :=
          (BitVec.slice __opcode 30 1)
        (decode_fmls_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_fp16_simd (real := real)
          Rd Rn H o2 Rm M L Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 29 23)) == (0b0011111#7 : (BitVec 7))) && (((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0x5#4 : (BitVec 4))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 10 10)) == (0#1 : (BitVec 1)))))) : Bool) : Bool), 392, (do
        let Rd :=
          (BitVec.slice __opcode 0
            5)
        let Rn :=
          (BitVec.slice __opcode 5
            5)
        let H :=
          (BitVec.slice __opcode
            11 1)
        let o2 :=
          (BitVec.slice __opcode
            14 1)
        let Rm :=
          (BitVec.slice __opcode
            16 4)
        let M :=
          (BitVec.slice __opcode
            20 1)
        let L :=
          (BitVec.slice __opcode
            21 1)
        let sz :=
          (BitVec.slice __opcode
            22 1)
        let Q :=
          (BitVec.slice __opcode
            30 1)
        (decode_fmls_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_fp_simd (real := real)
          Rd Rn H o2 Rm M L sz Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 29 21)) == (0b001110010#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000011#6 : (BitVec 6))))) : Bool) : Bool), 393, (do
        let Rd :=
          (BitVec.slice
            __opcode 0 5)
        let Rn :=
          (BitVec.slice
            __opcode 5 5)
        let Rm :=
          (BitVec.slice
            __opcode 16 5)
        let a :=
          (BitVec.slice
            __opcode 23 1)
        let Q :=
          (BitVec.slice
            __opcode 30 1)
        (decode_fmla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_fp16_fused (real := real)
          Rd Rn Rm a Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 29 23)) == (0b0011100#7 : (BitVec 7))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b110011#6 : (BitVec 6)))))) : Bool) : Bool), 394, (do
        let Rd :=
          (BitVec.slice
            __opcode 0 5)
        let Rn :=
          (BitVec.slice
            __opcode 5 5)
        let Rm :=
          (BitVec.slice
            __opcode 16 5)
        let sz :=
          (BitVec.slice
            __opcode 22 1)
        let op :=
          (BitVec.slice
            __opcode 23 1)
        let Q :=
          (BitVec.slice
            __opcode 30 1)
        (decode_fmla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_fp_fused (real := real)
          Rd Rn Rm sz op Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 29 21)) == (0b001110110#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000011#6 : (BitVec 6))))) : Bool) : Bool), 395, (do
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
        let a :=
          (BitVec.slice
            __opcode
            23 1)
        let Q :=
          (BitVec.slice
            __opcode
            30 1)
        (decode_fmls_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_fp16_fused (real := real)
          Rd Rn Rm a Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 29 23)) == (0b0011101#7 : (BitVec 7))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b110011#6 : (BitVec 6)))))) : Bool) : Bool), 396, (do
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
        let sz :=
          (BitVec.slice
            __opcode
            22 1)
        let op :=
          (BitVec.slice
            __opcode
            23 1)
        let Q :=
          (BitVec.slice
            __opcode
            30 1)
        (decode_fmls_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_fp_fused (real := real)
          Rd Rn Rm
          sz op Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 29 22)) == (0x3E#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0x0#4 : (BitVec 4))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 10 10)) == (0#1 : (BitVec 1)))))) : Bool) : Bool), 397, (do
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
        let S :=
          (BitVec.slice
            __opcode
            14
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
        (decode_fmlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_mul_norounding_i_lower (real := real)
          Rd
          Rn H
          S Rm
          M L
          sz Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 29 22)) == (0xBE#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0x8#4 : (BitVec 4))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 10 10)) == (0#1 : (BitVec 1)))))) : Bool) : Bool), 398, (do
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
        let S :=
          (BitVec.slice
            __opcode
            14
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
        (decode_fmlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_mul_norounding_i_upper (real := real)
          Rd
          Rn
          H
          S
          Rm
          M
          L
          sz
          Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 29 22)) == (0x3E#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0x4#4 : (BitVec 4))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 10 10)) == (0#1 : (BitVec 1)))))) : Bool) : Bool), 399, (do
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
        let S :=
          (BitVec.slice
            __opcode
            14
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
        (decode_fmlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_mul_norounding_i_lower (real := real)
          Rd
          Rn
          H
          S
          Rm
          M
          L
          sz
          Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 29 22)) == (0xBE#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0xC#4 : (BitVec 4))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 10 10)) == (0#1 : (BitVec 1)))))) : Bool) : Bool), 400, (do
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
        let S :=
          (BitVec.slice
            __opcode
            14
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
        (decode_fmlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_mul_norounding_i_upper (real := real)
          Rd
          Rn
          H
          S
          Rm
          M
          L
          sz
          Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 29 21)) == (0b001110001#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111011#6 : (BitVec 6))))) : Bool) : Bool), 401, (do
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
        let S :=
          (BitVec.slice
            __opcode
            23
            1)
        let Q :=
          (BitVec.slice
            __opcode
            30
            1)
        (decode_fmlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_fp_mul_norounding_lower (real := real)
          Rd
          Rn
          Rm
          sz
          S
          Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 29 21)) == (0b101110001#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b110011#6 : (BitVec 6))))) : Bool) : Bool), 402, (do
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
        let S :=
          (BitVec.slice
            __opcode
            23
            1)
        let Q :=
          (BitVec.slice
            __opcode
            30
            1)
        (decode_fmlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_fp_mul_norounding_upper (real := real)
          Rd
          Rn
          Rm
          sz
          S
          Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 29 21)) == (0b001110101#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111011#6 : (BitVec 6))))) : Bool) : Bool), 403, (do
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
        let S :=
          (BitVec.slice
            __opcode
            23
            1)
        let Q :=
          (BitVec.slice
            __opcode
            30
            1)
        (decode_fmlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_fp_mul_norounding_lower (real := real)
          Rd
          Rn
          Rm
          sz
          S
          Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 29 21)) == (0b101110101#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b110011#6 : (BitVec 6))))) : Bool) : Bool), 404, (do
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
        let S :=
          (BitVec.slice
            __opcode
            23
            1)
        let Q :=
          (BitVec.slice
            __opcode
            30
            1)
        (decode_fmlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_fp_mul_norounding_upper (real := real)
          Rd
          Rn
          Rm
          sz
          S
          Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 29 19)) == (0b00111100000#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111111#6 : (BitVec 6))))) : Bool) : Bool), 405, (do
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
        let Q :=
          (BitVec.slice
            __opcode
            30
            1)
        (decode_fmov_advsimd_aarch64_instrs_vector_fp16_movi
          Rd
          h
          g
          f
          e
          d
          c
          b
          a
          Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 10) (Sail.BitVec.extractLsb __opcode 28 19)) == (0b0111100000#10 : (BitVec 10))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111101#6 : (BitVec 6))))) : Bool) : Bool), 406, (do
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
        (decode_fmov_advsimd_aarch64_instrs_vector_logical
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
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x1E#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 12 5)) == (0x80#8 : (BitVec 8))))) : Bool) : Bool), 407, (do
        let Rd :=
          (BitVec.slice
            __opcode
            0
            5)
        let imm8 :=
          (BitVec.slice
            __opcode
            13
            8)
        let ftype :=
          (BitVec.slice
            __opcode
            22
            2)
        (decode_fmov_float_imm_aarch64_instrs_float_move_fp_imm
          Rd
          imm8
          ftype)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 29 21)) == (0b101110010#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000111#6 : (BitVec 6))))) : Bool) : Bool), 408, (do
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
        (decode_fmul_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_fp16_product (real := real)
          Rd
          Rn
          Rm
          Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 29 23)) == (0b1011100#7 : (BitVec 7))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b110111#6 : (BitVec 6)))))) : Bool) : Bool), 409, (do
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
        let Q :=
          (BitVec.slice
            __opcode
            30
            1)
        (decode_fmul_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_fp_product (real := real)
          Rd
          Rn
          Rm
          sz
          Q)
        (pure false))⟩ ]

end
end IsaWitness.Std.Cycle.RegistryV2.Model
