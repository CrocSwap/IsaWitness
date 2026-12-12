/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Site
public import ArmFull.Fn.M1330

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.exception

def dataProcFPSIMDSeg4Sites (real : Type) [SailReal real] (__opcode : BitVec 32) : List (Site Bool) := [
    ⟨(((((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 30 24)) == (0b0011110#7 : (BitVec 7))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0x8C0#12 : (BitVec 12)))) : Bool) : Bool), 297, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let opcode := (BitVec.slice __opcode 16 3)
        let rmode := (BitVec.slice __opcode 19 2)
        let ftype := (BitVec.slice __opcode 22 2)
        let sf := (BitVec.slice __opcode 31 1)
        (decode_ucvtf_float_int_aarch64_instrs_float_convert_int (real := real) Rd Rn opcode rmode ftype sf)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 29 23)) == (0b0011100#7 : (BitVec 7))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0x85E#12 : (BitVec 12))))) : Bool) : Bool), 298, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let sz := (BitVec.slice __opcode 22 1)
        let Q := (BitVec.slice __opcode 30 1)
        (decode_fcvtl_advsimd_aarch64_instrs_vector_arithmetic_unary_float_widen (real := real) Rd Rn sz Q)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b0101111001111001101110#22 : (BitVec 22))) : Bool) : Bool), 299, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let o1 := (BitVec.slice __opcode 12 1)
        let o2 := (BitVec.slice __opcode 23 1)
        let U := (BitVec.slice __opcode 29 1)
        (decode_fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd (real := real)
          Rd Rn o1 o2 U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b010111100#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0x86E#12 : (BitVec 12)))) : Bool) : Bool), 300, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let o1 := (BitVec.slice __opcode 12 1)
        let sz := (BitVec.slice __opcode 22 1)
        let o2 := (BitVec.slice __opcode 23 1)
        let U := (BitVec.slice __opcode 29 1)
        (decode_fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd (real := real)
          Rd Rn o1 sz o2 U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 20) (Sail.BitVec.extractLsb __opcode 29 10)) == (0x39E6E#20 : (BitVec 20)))) : Bool) : Bool), 301, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let o1 := (BitVec.slice __opcode 12 1)
        let o2 := (BitVec.slice __opcode 23 1)
        let U := (BitVec.slice __opcode 29 1)
        let Q := (BitVec.slice __opcode 30 1)
        (decode_fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd (real := real)
          Rd Rn o1 o2 U Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 29 23)) == (0b0011100#7 : (BitVec 7))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0x86E#12 : (BitVec 12))))) : Bool) : Bool), 302, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let o1 := (BitVec.slice __opcode 12 1)
        let sz := (BitVec.slice __opcode 22 1)
        let o2 := (BitVec.slice __opcode 23 1)
        let U := (BitVec.slice __opcode 29 1)
        let Q := (BitVec.slice __opcode 30 1)
        (decode_fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd (real := real)
          Rd Rn o1 sz o2 U Q)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b0111111001111001101110#22 : (BitVec 22))) : Bool) : Bool), 303, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let o1 := (BitVec.slice __opcode 12 1)
        let o2 := (BitVec.slice __opcode 23 1)
        let U := (BitVec.slice __opcode 29 1)
        (decode_fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd (real := real)
          Rd Rn o1 o2 U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b011111100#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0x86E#12 : (BitVec 12)))) : Bool) : Bool), 304, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let o1 := (BitVec.slice __opcode 12 1)
        let sz := (BitVec.slice __opcode 22 1)
        let o2 := (BitVec.slice __opcode 23 1)
        let U := (BitVec.slice __opcode 29 1)
        (decode_fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd (real := real)
          Rd Rn o1 sz o2 U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 20) (Sail.BitVec.extractLsb __opcode 29 10)) == (0xB9E6E#20 : (BitVec 20)))) : Bool) : Bool), 305, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let o1 := (BitVec.slice __opcode 12 1)
        let o2 := (BitVec.slice __opcode 23 1)
        let U := (BitVec.slice __opcode 29 1)
        let Q := (BitVec.slice __opcode 30 1)
        (decode_fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd (real := real)
          Rd Rn o1 o2 U Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 29 23)) == (0b1011100#7 : (BitVec 7))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0x86E#12 : (BitVec 12))))) : Bool) : Bool), 306, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let o1 := (BitVec.slice __opcode 12 1)
        let sz := (BitVec.slice __opcode 22 1)
        let o2 := (BitVec.slice __opcode 23 1)
        let U := (BitVec.slice __opcode 29 1)
        let Q := (BitVec.slice __opcode 30 1)
        (decode_fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd (real := real)
          Rd Rn o1 sz o2 U Q)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b0101111001111001101010#22 : (BitVec 22))) : Bool) : Bool), 307, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let o1 := (BitVec.slice __opcode 12 1)
        let o2 := (BitVec.slice __opcode 23 1)
        let U := (BitVec.slice __opcode 29 1)
        (decode_fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd (real := real)
          Rd Rn o1 o2 U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b010111100#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0x86A#12 : (BitVec 12)))) : Bool) : Bool), 308, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let o1 := (BitVec.slice __opcode 12 1)
        let sz := (BitVec.slice __opcode 22 1)
        let o2 := (BitVec.slice __opcode 23 1)
        let U := (BitVec.slice __opcode 29 1)
        (decode_fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd (real := real)
          Rd Rn o1 sz o2 U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 20) (Sail.BitVec.extractLsb __opcode 29 10)) == (0x39E6A#20 : (BitVec 20)))) : Bool) : Bool), 309, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let o1 := (BitVec.slice __opcode 12 1)
        let o2 := (BitVec.slice __opcode 23 1)
        let U := (BitVec.slice __opcode 29 1)
        let Q := (BitVec.slice __opcode 30 1)
        (decode_fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd (real := real)
          Rd Rn o1 o2 U Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 29 23)) == (0b0011100#7 : (BitVec 7))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0x86A#12 : (BitVec 12))))) : Bool) : Bool), 310, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let o1 := (BitVec.slice __opcode 12 1)
        let sz := (BitVec.slice __opcode 22 1)
        let o2 := (BitVec.slice __opcode 23 1)
        let U := (BitVec.slice __opcode 29 1)
        let Q := (BitVec.slice __opcode 30 1)
        (decode_fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd (real := real)
          Rd Rn o1 sz o2 U Q)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b0111111001111001101010#22 : (BitVec 22))) : Bool) : Bool), 311, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let o1 := (BitVec.slice __opcode 12 1)
        let o2 := (BitVec.slice __opcode 23 1)
        let U := (BitVec.slice __opcode 29 1)
        (decode_fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd (real := real)
          Rd Rn o1 o2 U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b011111100#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0x86A#12 : (BitVec 12)))) : Bool) : Bool), 312, (do
        let Rd :=
          (BitVec.slice __opcode 0 5)
        let Rn :=
          (BitVec.slice __opcode 5 5)
        let o1 :=
          (BitVec.slice __opcode 12 1)
        let sz :=
          (BitVec.slice __opcode 22 1)
        let o2 :=
          (BitVec.slice __opcode 23 1)
        let U :=
          (BitVec.slice __opcode 29 1)
        (decode_fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd (real := real)
          Rd Rn o1 sz o2 U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 20) (Sail.BitVec.extractLsb __opcode 29 10)) == (0xB9E6A#20 : (BitVec 20)))) : Bool) : Bool), 313, (do
        let Rd :=
          (BitVec.slice __opcode 0 5)
        let Rn :=
          (BitVec.slice __opcode 5 5)
        let o1 :=
          (BitVec.slice __opcode 12 1)
        let o2 :=
          (BitVec.slice __opcode 23 1)
        let U :=
          (BitVec.slice __opcode 29 1)
        let Q :=
          (BitVec.slice __opcode 30 1)
        (decode_fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd (real := real)
          Rd Rn o1 o2 U Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 29 23)) == (0b1011100#7 : (BitVec 7))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0x86A#12 : (BitVec 12))))) : Bool) : Bool), 314, (do
        let Rd :=
          (BitVec.slice __opcode 0
            5)
        let Rn :=
          (BitVec.slice __opcode 5
            5)
        let o1 :=
          (BitVec.slice __opcode
            12 1)
        let sz :=
          (BitVec.slice __opcode
            22 1)
        let o2 :=
          (BitVec.slice __opcode
            23 1)
        let U :=
          (BitVec.slice __opcode
            29 1)
        let Q :=
          (BitVec.slice __opcode
            30 1)
        (decode_fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd (real := real)
          Rd Rn o1 sz o2 U Q)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b0101111011111001101010#22 : (BitVec 22))) : Bool) : Bool), 315, (do
        let Rd :=
          (BitVec.slice
            __opcode 0 5)
        let Rn :=
          (BitVec.slice
            __opcode 5 5)
        let o1 :=
          (BitVec.slice
            __opcode 12 1)
        let o2 :=
          (BitVec.slice
            __opcode 23 1)
        let U :=
          (BitVec.slice
            __opcode 29 1)
        (decode_fcvtps_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd (real := real)
          Rd Rn o1 o2 U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b010111101#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0x86A#12 : (BitVec 12)))) : Bool) : Bool), 316, (do
        let Rd :=
          (BitVec.slice
            __opcode 0 5)
        let Rn :=
          (BitVec.slice
            __opcode 5 5)
        let o1 :=
          (BitVec.slice
            __opcode 12 1)
        let sz :=
          (BitVec.slice
            __opcode 22 1)
        let o2 :=
          (BitVec.slice
            __opcode 23 1)
        let U :=
          (BitVec.slice
            __opcode 29 1)
        (decode_fcvtps_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd (real := real)
          Rd Rn o1 sz o2 U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 20) (Sail.BitVec.extractLsb __opcode 29 10)) == (0x3BE6A#20 : (BitVec 20)))) : Bool) : Bool), 317, (do
        let Rd :=
          (BitVec.slice
            __opcode 0
            5)
        let Rn :=
          (BitVec.slice
            __opcode 5
            5)
        let o1 :=
          (BitVec.slice
            __opcode
            12 1)
        let o2 :=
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
        (decode_fcvtps_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd (real := real)
          Rd Rn o1 o2
          U Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 29 23)) == (0b0011101#7 : (BitVec 7))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0x86A#12 : (BitVec 12))))) : Bool) : Bool), 318, (do
        let Rd :=
          (BitVec.slice
            __opcode
            0 5)
        let Rn :=
          (BitVec.slice
            __opcode
            5 5)
        let o1 :=
          (BitVec.slice
            __opcode
            12 1)
        let sz :=
          (BitVec.slice
            __opcode
            22 1)
        let o2 :=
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
        (decode_fcvtps_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd (real := real)
          Rd Rn o1
          sz o2 U
          Q)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b0111111011111001101010#22 : (BitVec 22))) : Bool) : Bool), 319, (do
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
            12
            1)
        let o2 :=
          (BitVec.slice
            __opcode
            23
            1)
        let U :=
          (BitVec.slice
            __opcode
            29
            1)
        (decode_fcvtpu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd (real := real)
          Rd
          Rn
          o1
          o2 U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b011111101#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0x86A#12 : (BitVec 12)))) : Bool) : Bool), 320, (do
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
            12
            1)
        let sz :=
          (BitVec.slice
            __opcode
            22
            1)
        let o2 :=
          (BitVec.slice
            __opcode
            23
            1)
        let U :=
          (BitVec.slice
            __opcode
            29
            1)
        (decode_fcvtpu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd (real := real)
          Rd
          Rn
          o1
          sz
          o2
          U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 20) (Sail.BitVec.extractLsb __opcode 29 10)) == (0xBBE6A#20 : (BitVec 20)))) : Bool) : Bool), 321, (do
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
            12
            1)
        let o2 :=
          (BitVec.slice
            __opcode
            23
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
        (decode_fcvtpu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd (real := real)
          Rd
          Rn
          o1
          o2
          U
          Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 29 23)) == (0b1011101#7 : (BitVec 7))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0x86A#12 : (BitVec 12))))) : Bool) : Bool), 322, (do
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
            12
            1)
        let sz :=
          (BitVec.slice
            __opcode
            22
            1)
        let o2 :=
          (BitVec.slice
            __opcode
            23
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
        (decode_fcvtpu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd (real := real)
          Rd
          Rn
          o1
          sz
          o2
          U
          Q)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b0101111011111001101110#22 : (BitVec 22))) : Bool) : Bool), 323, (do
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
            12
            1)
        let o2 :=
          (BitVec.slice
            __opcode
            23
            1)
        let U :=
          (BitVec.slice
            __opcode
            29
            1)
        (decode_fcvtzs_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd (real := real)
          Rd
          Rn
          o1
          o2
          U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b010111101#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0x86E#12 : (BitVec 12)))) : Bool) : Bool), 324, (do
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
            12
            1)
        let sz :=
          (BitVec.slice
            __opcode
            22
            1)
        let o2 :=
          (BitVec.slice
            __opcode
            23
            1)
        let U :=
          (BitVec.slice
            __opcode
            29
            1)
        (decode_fcvtzs_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd (real := real)
          Rd
          Rn
          o1
          sz
          o2
          U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 20) (Sail.BitVec.extractLsb __opcode 29 10)) == (0x3BE6E#20 : (BitVec 20)))) : Bool) : Bool), 325, (do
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
            12
            1)
        let o2 :=
          (BitVec.slice
            __opcode
            23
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
        (decode_fcvtzs_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd (real := real)
          Rd
          Rn
          o1
          o2
          U
          Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 29 23)) == (0b0011101#7 : (BitVec 7))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0x86E#12 : (BitVec 12))))) : Bool) : Bool), 326, (do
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
            12
            1)
        let sz :=
          (BitVec.slice
            __opcode
            22
            1)
        let o2 :=
          (BitVec.slice
            __opcode
            23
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
        (decode_fcvtzs_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd (real := real)
          Rd
          Rn
          o1
          sz
          o2
          U
          Q)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b0111111011111001101110#22 : (BitVec 22))) : Bool) : Bool), 327, (do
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
            12
            1)
        let o2 :=
          (BitVec.slice
            __opcode
            23
            1)
        let U :=
          (BitVec.slice
            __opcode
            29
            1)
        (decode_fcvtzu_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd (real := real)
          Rd
          Rn
          o1
          o2
          U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b011111101#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0x86E#12 : (BitVec 12)))) : Bool) : Bool), 328, (do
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
            12
            1)
        let sz :=
          (BitVec.slice
            __opcode
            22
            1)
        let o2 :=
          (BitVec.slice
            __opcode
            23
            1)
        let U :=
          (BitVec.slice
            __opcode
            29
            1)
        (decode_fcvtzu_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd (real := real)
          Rd
          Rn
          o1
          sz
          o2
          U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 20) (Sail.BitVec.extractLsb __opcode 29 10)) == (0xBBE6E#20 : (BitVec 20)))) : Bool) : Bool), 329, (do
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
            12
            1)
        let o2 :=
          (BitVec.slice
            __opcode
            23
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
        (decode_fcvtzu_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd (real := real)
          Rd
          Rn
          o1
          o2
          U
          Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 29 23)) == (0b1011101#7 : (BitVec 7))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0x86E#12 : (BitVec 12))))) : Bool) : Bool), 330, (do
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
            12
            1)
        let sz :=
          (BitVec.slice
            __opcode
            22
            1)
        let o2 :=
          (BitVec.slice
            __opcode
            23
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
        (decode_fcvtzu_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd (real := real)
          Rd
          Rn
          o1
          sz
          o2
          U
          Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 29 23)) == (0b0011100#7 : (BitVec 7))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0x85A#12 : (BitVec 12))))) : Bool) : Bool), 331, (do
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
        (decode_fcvtn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_narrow (real := real)
          Rd
          Rn
          sz
          Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b011111100#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0x85A#12 : (BitVec 12)))) : Bool) : Bool), 332, (do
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
        (decode_fcvtxn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_xtn_sisd (real := real)
          Rd
          Rn
          sz)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 29 23)) == (0b1011100#7 : (BitVec 7))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0x85A#12 : (BitVec 12))))) : Bool) : Bool), 333, (do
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
        (decode_fcvtxn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_xtn_simd (real := real)
          Rd
          Rn
          sz
          Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 30 24)) == (0b0011110#7 : (BitVec 7))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 21 16)) == (0b011000#6 : (BitVec 6)))) : Bool) : Bool), 334, (do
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
        let scale :=
          (BitVec.slice
            __opcode
            10
            6)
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
        (decode_fcvtzs_float_fix_aarch64_instrs_float_convert_fix (real := real)
          Rd
          Rn
          scale
          opcode
          rmode
          ftype
          sf)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 30 24)) == (0b0011110#7 : (BitVec 7))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 21 16)) == (0b011001#6 : (BitVec 6)))) : Bool) : Bool), 335, (do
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
        let scale :=
          (BitVec.slice
            __opcode
            10
            6)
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
        (decode_fcvtzu_float_fix_aarch64_instrs_float_convert_fix (real := real)
          Rd
          Rn
          scale
          opcode
          rmode
          ftype
          sf)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 30 24)) == (0b0011110#7 : (BitVec 7))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 21 16)) == (0b000010#6 : (BitVec 6)))) : Bool) : Bool), 336, (do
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
        let scale :=
          (BitVec.slice
            __opcode
            10
            6)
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
        (decode_scvtf_float_fix_aarch64_instrs_float_convert_fix (real := real)
          Rd
          Rn
          scale
          opcode
          rmode
          ftype
          sf)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 30 24)) == (0b0011110#7 : (BitVec 7))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 21 16)) == (0b000011#6 : (BitVec 6)))) : Bool) : Bool), 337, (do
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
        let scale :=
          (BitVec.slice
            __opcode
            10
            6)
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
        (decode_ucvtf_float_fix_aarch64_instrs_float_convert_fix (real := real)
          Rd
          Rn
          scale
          opcode
          rmode
          ftype
          sf)
        (pure false))⟩ ]

end
end IsaWitness.Std.Cycle.RegistryV2.Model
