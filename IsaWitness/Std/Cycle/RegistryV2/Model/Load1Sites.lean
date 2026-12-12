/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Site
public import ArmFull.Fn.M1503

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.exception

def load1Sites (__opcode : BitVec 32) : List (Site Bool) := [
    ⟨((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b1101100100011111000011#22 : (BitVec 22))) : Bool) : Bool), 475, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let opc := (BitVec.slice __opcode 12 3)
        (decode_gcsstr_aarch64_instrs_memory_gcs_general_register Rt Rn opc)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b1101100100011111000111#22 : (BitVec 22))) : Bool) : Bool), 476, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let opc := (BitVec.slice __opcode 12 3)
        (decode_gcssttr_aarch64_instrs_memory_gcs_general_register Rt Rn opc)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 14) (Sail.BitVec.extractLsb __opcode 29 16)) == (0b00110101000000#14 : (BitVec 14))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 13 13)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 484, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let size := (BitVec.slice __opcode 10 2)
        let S := (BitVec.slice __opcode 12 1)
        let opcode := (BitVec.slice __opcode 13 3)
        let o2 := (BitVec.slice __opcode 16 1)
        let R := (BitVec.slice __opcode 21 1)
        let L := (BitVec.slice __opcode 22 1)
        let Q := (BitVec.slice __opcode 30 1)
        (decode_ld1_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb Rt Rn size S opcode
          o2 R L Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 29 21)) == (0b001101110#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 13 13)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 485, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let size := (BitVec.slice __opcode 10 2)
        let S := (BitVec.slice __opcode 12 1)
        let opcode := (BitVec.slice __opcode 13 3)
        let Rm := (BitVec.slice __opcode 16 5)
        let R := (BitVec.slice __opcode 21 1)
        let L := (BitVec.slice __opcode 22 1)
        let Q := (BitVec.slice __opcode 30 1)
        (decode_ld1_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc Rt Rn size S
          opcode Rm R L Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 18) (Sail.BitVec.extractLsb __opcode 29 12)) == (0b001101010000001100#18 : (BitVec 18)))) : Bool) : Bool), 486, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let size := (BitVec.slice __opcode 10 2)
        let S := (BitVec.slice __opcode 12 1)
        let opcode := (BitVec.slice __opcode 13 3)
        let o2 := (BitVec.slice __opcode 16 1)
        let R := (BitVec.slice __opcode 21 1)
        let L := (BitVec.slice __opcode 22 1)
        let Q := (BitVec.slice __opcode 30 1)
        (decode_ld1r_advsimd_aarch64_instrs_memory_vector_single_no_wb Rt Rn size S
          opcode o2 R L Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 29 21)) == (0b001101110#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0xC#4 : (BitVec 4))))) : Bool) : Bool), 487, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let size := (BitVec.slice __opcode 10 2)
        let S := (BitVec.slice __opcode 12 1)
        let opcode := (BitVec.slice __opcode 13 3)
        let Rm := (BitVec.slice __opcode 16 5)
        let R := (BitVec.slice __opcode 21 1)
        let L := (BitVec.slice __opcode 22 1)
        let Q := (BitVec.slice __opcode 30 1)
        (decode_ld1r_advsimd_aarch64_instrs_memory_vector_single_post_inc Rt Rn
          size S opcode Rm R L Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 14) (Sail.BitVec.extractLsb __opcode 29 16)) == (0b00110101100000#14 : (BitVec 14))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 13 13)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 488, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let size := (BitVec.slice __opcode 10 2)
        let S := (BitVec.slice __opcode 12 1)
        let opcode := (BitVec.slice __opcode 13 3)
        let o2 := (BitVec.slice __opcode 16 1)
        let R := (BitVec.slice __opcode 21 1)
        let L := (BitVec.slice __opcode 22 1)
        let Q := (BitVec.slice __opcode 30 1)
        (decode_ld2_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb Rt
          Rn size S opcode o2 R L Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 29 21)) == (0b001101111#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 13 13)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 489, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let size := (BitVec.slice __opcode 10 2)
        let S := (BitVec.slice __opcode 12 1)
        let opcode := (BitVec.slice __opcode 13 3)
        let Rm := (BitVec.slice __opcode 16 5)
        let R := (BitVec.slice __opcode 21 1)
        let L := (BitVec.slice __opcode 22 1)
        let Q := (BitVec.slice __opcode 30 1)
        (decode_ld2_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc
          Rt Rn size S opcode Rm R L Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 18) (Sail.BitVec.extractLsb __opcode 29 12)) == (0b001101011000001100#18 : (BitVec 18)))) : Bool) : Bool), 490, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let size := (BitVec.slice __opcode 10 2)
        let S := (BitVec.slice __opcode 12 1)
        let opcode := (BitVec.slice __opcode 13 3)
        let o2 := (BitVec.slice __opcode 16 1)
        let R := (BitVec.slice __opcode 21 1)
        let L := (BitVec.slice __opcode 22 1)
        let Q := (BitVec.slice __opcode 30 1)
        (decode_ld2r_advsimd_aarch64_instrs_memory_vector_single_no_wb
          Rt Rn size S opcode o2 R L Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 29 21)) == (0b001101111#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0xC#4 : (BitVec 4))))) : Bool) : Bool), 491, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let size := (BitVec.slice __opcode 10 2)
        let S := (BitVec.slice __opcode 12 1)
        let opcode := (BitVec.slice __opcode 13 3)
        let Rm := (BitVec.slice __opcode 16 5)
        let R := (BitVec.slice __opcode 21 1)
        let L := (BitVec.slice __opcode 22 1)
        let Q := (BitVec.slice __opcode 30 1)
        (decode_ld2r_advsimd_aarch64_instrs_memory_vector_single_post_inc
          Rt Rn size S opcode Rm R L Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 14) (Sail.BitVec.extractLsb __opcode 29 16)) == (0b00110101000000#14 : (BitVec 14))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 13 13)) == (1#1 : (BitVec 1))))) : Bool) : Bool), 492, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let size := (BitVec.slice __opcode 10 2)
        let S := (BitVec.slice __opcode 12 1)
        let opcode := (BitVec.slice __opcode 13 3)
        let o2 := (BitVec.slice __opcode 16 1)
        let R := (BitVec.slice __opcode 21 1)
        let L := (BitVec.slice __opcode 22 1)
        let Q := (BitVec.slice __opcode 30 1)
        (decode_ld3_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb
          Rt Rn size S opcode o2 R L Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 29 21)) == (0b001101110#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 13 13)) == (1#1 : (BitVec 1))))) : Bool) : Bool), 493, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let size := (BitVec.slice __opcode 10 2)
        let S := (BitVec.slice __opcode 12 1)
        let opcode := (BitVec.slice __opcode 13 3)
        let Rm := (BitVec.slice __opcode 16 5)
        let R := (BitVec.slice __opcode 21 1)
        let L := (BitVec.slice __opcode 22 1)
        let Q := (BitVec.slice __opcode 30 1)
        (decode_ld3_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc
          Rt Rn size S opcode Rm R L Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 18) (Sail.BitVec.extractLsb __opcode 29 12)) == (0b001101010000001110#18 : (BitVec 18)))) : Bool) : Bool), 494, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let size := (BitVec.slice __opcode 10 2)
        let S := (BitVec.slice __opcode 12 1)
        let opcode := (BitVec.slice __opcode 13 3)
        let o2 := (BitVec.slice __opcode 16 1)
        let R := (BitVec.slice __opcode 21 1)
        let L := (BitVec.slice __opcode 22 1)
        let Q := (BitVec.slice __opcode 30 1)
        (decode_ld3r_advsimd_aarch64_instrs_memory_vector_single_no_wb
          Rt Rn size S opcode o2 R L Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 29 21)) == (0b001101110#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0xE#4 : (BitVec 4))))) : Bool) : Bool), 495, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let size := (BitVec.slice __opcode 10 2)
        let S := (BitVec.slice __opcode 12 1)
        let opcode := (BitVec.slice __opcode 13 3)
        let Rm := (BitVec.slice __opcode 16 5)
        let R := (BitVec.slice __opcode 21 1)
        let L := (BitVec.slice __opcode 22 1)
        let Q := (BitVec.slice __opcode 30 1)
        (decode_ld3r_advsimd_aarch64_instrs_memory_vector_single_post_inc
          Rt Rn size S opcode Rm R L Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 14) (Sail.BitVec.extractLsb __opcode 29 16)) == (0b00110101100000#14 : (BitVec 14))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 13 13)) == (1#1 : (BitVec 1))))) : Bool) : Bool), 496, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let size :=
          (BitVec.slice __opcode 10 2)
        let S := (BitVec.slice __opcode 12 1)
        let opcode :=
          (BitVec.slice __opcode 13 3)
        let o2 := (BitVec.slice __opcode 16 1)
        let R := (BitVec.slice __opcode 21 1)
        let L := (BitVec.slice __opcode 22 1)
        let Q := (BitVec.slice __opcode 30 1)
        (decode_ld4_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb
          Rt Rn size S opcode o2 R L Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 29 21)) == (0b001101111#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 13 13)) == (1#1 : (BitVec 1))))) : Bool) : Bool), 497, (do
        let Rt :=
          (BitVec.slice __opcode 0 5)
        let Rn :=
          (BitVec.slice __opcode 5 5)
        let size :=
          (BitVec.slice __opcode 10 2)
        let S :=
          (BitVec.slice __opcode 12 1)
        let opcode :=
          (BitVec.slice __opcode 13 3)
        let Rm :=
          (BitVec.slice __opcode 16 5)
        let R :=
          (BitVec.slice __opcode 21 1)
        let L :=
          (BitVec.slice __opcode 22 1)
        let Q :=
          (BitVec.slice __opcode 30 1)
        (decode_ld4_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc
          Rt Rn size S opcode Rm R L Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 18) (Sail.BitVec.extractLsb __opcode 29 12)) == (0b001101011000001110#18 : (BitVec 18)))) : Bool) : Bool), 498, (do
        let Rt :=
          (BitVec.slice __opcode 0 5)
        let Rn :=
          (BitVec.slice __opcode 5 5)
        let size :=
          (BitVec.slice __opcode 10 2)
        let S :=
          (BitVec.slice __opcode 12 1)
        let opcode :=
          (BitVec.slice __opcode 13 3)
        let o2 :=
          (BitVec.slice __opcode 16 1)
        let R :=
          (BitVec.slice __opcode 21 1)
        let L :=
          (BitVec.slice __opcode 22 1)
        let Q :=
          (BitVec.slice __opcode 30 1)
        (decode_ld4r_advsimd_aarch64_instrs_memory_vector_single_no_wb
          Rt Rn size S opcode o2 R L Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 29 21)) == (0b001101111#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0xE#4 : (BitVec 4))))) : Bool) : Bool), 499, (do
        let Rt :=
          (BitVec.slice __opcode 0
            5)
        let Rn :=
          (BitVec.slice __opcode 5
            5)
        let size :=
          (BitVec.slice __opcode
            10 2)
        let S :=
          (BitVec.slice __opcode
            12 1)
        let opcode :=
          (BitVec.slice __opcode
            13 3)
        let Rm :=
          (BitVec.slice __opcode
            16 5)
        let R :=
          (BitVec.slice __opcode
            21 1)
        let L :=
          (BitVec.slice __opcode
            22 1)
        let Q :=
          (BitVec.slice __opcode
            30 1)
        (decode_ld4r_advsimd_aarch64_instrs_memory_vector_single_post_inc
          Rt Rn size S opcode Rm R
          L Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 14) (Sail.BitVec.extractLsb __opcode 29 16)) == (0b00110100000000#14 : (BitVec 14))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 13 13)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 500, (do
        let Rt :=
          (BitVec.slice
            __opcode 0 5)
        let Rn :=
          (BitVec.slice
            __opcode 5 5)
        let size :=
          (BitVec.slice
            __opcode 10 2)
        let S :=
          (BitVec.slice
            __opcode 12 1)
        let opcode :=
          (BitVec.slice
            __opcode 13 3)
        let o2 :=
          (BitVec.slice
            __opcode 16 1)
        let R :=
          (BitVec.slice
            __opcode 21 1)
        let L :=
          (BitVec.slice
            __opcode 22 1)
        let Q :=
          (BitVec.slice
            __opcode 30 1)
        (decode_st1_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb
          Rt Rn size S opcode
          o2 R L Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 29 21)) == (0b001101100#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 13 13)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 501, (do
        let Rt :=
          (BitVec.slice
            __opcode 0 5)
        let Rn :=
          (BitVec.slice
            __opcode 5 5)
        let size :=
          (BitVec.slice
            __opcode 10 2)
        let S :=
          (BitVec.slice
            __opcode 12 1)
        let opcode :=
          (BitVec.slice
            __opcode 13 3)
        let Rm :=
          (BitVec.slice
            __opcode 16 5)
        let R :=
          (BitVec.slice
            __opcode 21 1)
        let L :=
          (BitVec.slice
            __opcode 22 1)
        let Q :=
          (BitVec.slice
            __opcode 30 1)
        (decode_st1_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc
          Rt Rn size S
          opcode Rm R L Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 14) (Sail.BitVec.extractLsb __opcode 29 16)) == (0b00110100100000#14 : (BitVec 14))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 13 13)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 502, (do
        let Rt :=
          (BitVec.slice
            __opcode 0
            5)
        let Rn :=
          (BitVec.slice
            __opcode 5
            5)
        let size :=
          (BitVec.slice
            __opcode
            10 2)
        let S :=
          (BitVec.slice
            __opcode
            12 1)
        let opcode :=
          (BitVec.slice
            __opcode
            13 3)
        let o2 :=
          (BitVec.slice
            __opcode
            16 1)
        let R :=
          (BitVec.slice
            __opcode
            21 1)
        let L :=
          (BitVec.slice
            __opcode
            22 1)
        let Q :=
          (BitVec.slice
            __opcode
            30 1)
        (decode_st2_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb
          Rt Rn size S
          opcode o2 R
          L Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 29 21)) == (0b001101101#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 13 13)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 503, (do
        let Rt :=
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
            10 2)
        let S :=
          (BitVec.slice
            __opcode
            12 1)
        let opcode :=
          (BitVec.slice
            __opcode
            13 3)
        let Rm :=
          (BitVec.slice
            __opcode
            16 5)
        let R :=
          (BitVec.slice
            __opcode
            21 1)
        let L :=
          (BitVec.slice
            __opcode
            22 1)
        let Q :=
          (BitVec.slice
            __opcode
            30 1)
        (decode_st2_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc
          Rt Rn
          size S
          opcode
          Rm R L Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 14) (Sail.BitVec.extractLsb __opcode 29 16)) == (0b00110100000000#14 : (BitVec 14))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 13 13)) == (1#1 : (BitVec 1))))) : Bool) : Bool), 504, (do
        let Rt :=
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
            10
            2)
        let S :=
          (BitVec.slice
            __opcode
            12
            1)
        let opcode :=
          (BitVec.slice
            __opcode
            13
            3)
        let o2 :=
          (BitVec.slice
            __opcode
            16
            1)
        let R :=
          (BitVec.slice
            __opcode
            21
            1)
        let L :=
          (BitVec.slice
            __opcode
            22
            1)
        let Q :=
          (BitVec.slice
            __opcode
            30
            1)
        (decode_st3_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb
          Rt
          Rn
          size
          S
          opcode
          o2 R
          L Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 29 21)) == (0b001101100#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 13 13)) == (1#1 : (BitVec 1))))) : Bool) : Bool), 505, (do
        let Rt :=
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
            10
            2)
        let S :=
          (BitVec.slice
            __opcode
            12
            1)
        let opcode :=
          (BitVec.slice
            __opcode
            13
            3)
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
        let R :=
          (BitVec.slice
            __opcode
            21
            1)
        let L :=
          (BitVec.slice
            __opcode
            22
            1)
        let Q :=
          (BitVec.slice
            __opcode
            30
            1)
        (decode_st3_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc
          Rt
          Rn
          size
          S
          opcode
          Rm
          R
          L
          Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 14) (Sail.BitVec.extractLsb __opcode 29 16)) == (0b00110100100000#14 : (BitVec 14))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 13 13)) == (1#1 : (BitVec 1))))) : Bool) : Bool), 506, (do
        let Rt :=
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
            10
            2)
        let S :=
          (BitVec.slice
            __opcode
            12
            1)
        let opcode :=
          (BitVec.slice
            __opcode
            13
            3)
        let o2 :=
          (BitVec.slice
            __opcode
            16
            1)
        let R :=
          (BitVec.slice
            __opcode
            21
            1)
        let L :=
          (BitVec.slice
            __opcode
            22
            1)
        let Q :=
          (BitVec.slice
            __opcode
            30
            1)
        (decode_st4_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb
          Rt
          Rn
          size
          S
          opcode
          o2
          R
          L
          Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 29 21)) == (0b001101101#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 13 13)) == (1#1 : (BitVec 1))))) : Bool) : Bool), 507, (do
        let Rt :=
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
            10
            2)
        let S :=
          (BitVec.slice
            __opcode
            12
            1)
        let opcode :=
          (BitVec.slice
            __opcode
            13
            3)
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
        let R :=
          (BitVec.slice
            __opcode
            21
            1)
        let L :=
          (BitVec.slice
            __opcode
            22
            1)
        let Q :=
          (BitVec.slice
            __opcode
            30
            1)
        (decode_st4_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc
          Rt
          Rn
          size
          S
          opcode
          Rm
          R
          L
          Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 14) (Sail.BitVec.extractLsb __opcode 29 16)) == (0b00110001000000#14 : (BitVec 14))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 13 13)) == (1#1 : (BitVec 1))))) : Bool) : Bool), 508, (do
        let Rt :=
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
            10
            2)
        let opcode :=
          (BitVec.slice
            __opcode
            12
            4)
        let L :=
          (BitVec.slice
            __opcode
            22
            1)
        let Q :=
          (BitVec.slice
            __opcode
            30
            1)
        (decode_ld1_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb
          Rt
          Rn
          size
          opcode
          L
          Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 29 21)) == (0b001100110#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 13 13)) == (1#1 : (BitVec 1))))) : Bool) : Bool), 509, (do
        let Rt :=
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
            10
            2)
        let opcode :=
          (BitVec.slice
            __opcode
            12
            4)
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
        let L :=
          (BitVec.slice
            __opcode
            22
            1)
        let Q :=
          (BitVec.slice
            __opcode
            30
            1)
        (decode_ld1_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc
          Rt
          Rn
          size
          opcode
          Rm
          L
          Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 18) (Sail.BitVec.extractLsb __opcode 29 12)) == (0b001100010000001000#18 : (BitVec 18)))) : Bool) : Bool), 510, (do
        let Rt :=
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
            10
            2)
        let opcode :=
          (BitVec.slice
            __opcode
            12
            4)
        let L :=
          (BitVec.slice
            __opcode
            22
            1)
        let Q :=
          (BitVec.slice
            __opcode
            30
            1)
        (decode_ld2_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb
          Rt
          Rn
          size
          opcode
          L
          Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 29 21)) == (0b001100110#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0x8#4 : (BitVec 4))))) : Bool) : Bool), 511, (do
        let Rt :=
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
            10
            2)
        let opcode :=
          (BitVec.slice
            __opcode
            12
            4)
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
        let L :=
          (BitVec.slice
            __opcode
            22
            1)
        let Q :=
          (BitVec.slice
            __opcode
            30
            1)
        (decode_ld2_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc
          Rt
          Rn
          size
          opcode
          Rm
          L
          Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 18) (Sail.BitVec.extractLsb __opcode 29 12)) == (0b001100010000000100#18 : (BitVec 18)))) : Bool) : Bool), 512, (do
        let Rt :=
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
            10
            2)
        let opcode :=
          (BitVec.slice
            __opcode
            12
            4)
        let L :=
          (BitVec.slice
            __opcode
            22
            1)
        let Q :=
          (BitVec.slice
            __opcode
            30
            1)
        (decode_ld3_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb
          Rt
          Rn
          size
          opcode
          L
          Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 29 21)) == (0b001100110#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0x4#4 : (BitVec 4))))) : Bool) : Bool), 513, (do
        let Rt :=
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
            10
            2)
        let opcode :=
          (BitVec.slice
            __opcode
            12
            4)
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
        let L :=
          (BitVec.slice
            __opcode
            22
            1)
        let Q :=
          (BitVec.slice
            __opcode
            30
            1)
        (decode_ld3_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc
          Rt
          Rn
          size
          opcode
          Rm
          L
          Q)
        (pure false))⟩ ]

end
end IsaWitness.Std.Cycle.RegistryV2.Model
