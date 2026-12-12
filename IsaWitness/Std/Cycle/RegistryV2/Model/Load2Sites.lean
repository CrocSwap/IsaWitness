/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Site
public import ArmFull.Fn.M1504

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.exception

def load2Sites (__opcode : BitVec 32) : List (Site Bool) := [
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 18) (Sail.BitVec.extractLsb __opcode 29 12)) == (0b001100010000000000#18 : (BitVec 18)))) : Bool) : Bool), 514, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let size := (BitVec.slice __opcode 10 2)
        let opcode := (BitVec.slice __opcode 12 4)
        let L := (BitVec.slice __opcode 22 1)
        let Q := (BitVec.slice __opcode 30 1)
        (decode_ld4_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb Rt Rn size opcode L Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 29 21)) == (0b001100110#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0x0#4 : (BitVec 4))))) : Bool) : Bool), 515, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let size := (BitVec.slice __opcode 10 2)
        let opcode := (BitVec.slice __opcode 12 4)
        let Rm := (BitVec.slice __opcode 16 5)
        let L := (BitVec.slice __opcode 22 1)
        let Q := (BitVec.slice __opcode 30 1)
        (decode_ld4_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc Rt Rn size opcode
          Rm L Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 14) (Sail.BitVec.extractLsb __opcode 29 16)) == (0b00110000000000#14 : (BitVec 14))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 13 13)) == (1#1 : (BitVec 1))))) : Bool) : Bool), 516, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let size := (BitVec.slice __opcode 10 2)
        let opcode := (BitVec.slice __opcode 12 4)
        let L := (BitVec.slice __opcode 22 1)
        let Q := (BitVec.slice __opcode 30 1)
        (decode_st1_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb Rt Rn size opcode
          L Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 29 21)) == (0b001100100#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 13 13)) == (1#1 : (BitVec 1))))) : Bool) : Bool), 517, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let size := (BitVec.slice __opcode 10 2)
        let opcode := (BitVec.slice __opcode 12 4)
        let Rm := (BitVec.slice __opcode 16 5)
        let L := (BitVec.slice __opcode 22 1)
        let Q := (BitVec.slice __opcode 30 1)
        (decode_st1_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc Rt Rn size
          opcode Rm L Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 18) (Sail.BitVec.extractLsb __opcode 29 12)) == (0b001100000000001000#18 : (BitVec 18)))) : Bool) : Bool), 518, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let size := (BitVec.slice __opcode 10 2)
        let opcode := (BitVec.slice __opcode 12 4)
        let L := (BitVec.slice __opcode 22 1)
        let Q := (BitVec.slice __opcode 30 1)
        (decode_st2_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb Rt Rn
          size opcode L Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 29 21)) == (0b001100100#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0x8#4 : (BitVec 4))))) : Bool) : Bool), 519, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let size := (BitVec.slice __opcode 10 2)
        let opcode := (BitVec.slice __opcode 12 4)
        let Rm := (BitVec.slice __opcode 16 5)
        let L := (BitVec.slice __opcode 22 1)
        let Q := (BitVec.slice __opcode 30 1)
        (decode_st2_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc Rt
          Rn size opcode Rm L Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 18) (Sail.BitVec.extractLsb __opcode 29 12)) == (0b001100000000000100#18 : (BitVec 18)))) : Bool) : Bool), 520, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let size := (BitVec.slice __opcode 10 2)
        let opcode := (BitVec.slice __opcode 12 4)
        let L := (BitVec.slice __opcode 22 1)
        let Q := (BitVec.slice __opcode 30 1)
        (decode_st3_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb
          Rt Rn size opcode L Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 29 21)) == (0b001100100#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0x4#4 : (BitVec 4))))) : Bool) : Bool), 521, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let size := (BitVec.slice __opcode 10 2)
        let opcode := (BitVec.slice __opcode 12 4)
        let Rm := (BitVec.slice __opcode 16 5)
        let L := (BitVec.slice __opcode 22 1)
        let Q := (BitVec.slice __opcode 30 1)
        (decode_st3_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc
          Rt Rn size opcode Rm L Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 18) (Sail.BitVec.extractLsb __opcode 29 12)) == (0b001100000000000000#18 : (BitVec 18)))) : Bool) : Bool), 522, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let size := (BitVec.slice __opcode 10 2)
        let opcode := (BitVec.slice __opcode 12 4)
        let L := (BitVec.slice __opcode 22 1)
        let Q := (BitVec.slice __opcode 30 1)
        (decode_st4_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb
          Rt Rn size opcode L Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 29 21)) == (0b001100100#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0x0#4 : (BitVec 4))))) : Bool) : Bool), 523, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let size := (BitVec.slice __opcode 10 2)
        let opcode := (BitVec.slice __opcode 12 4)
        let Rm := (BitVec.slice __opcode 16 5)
        let L := (BitVec.slice __opcode 22 1)
        let Q := (BitVec.slice __opcode 30 1)
        (decode_st4_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc
          Rt Rn size opcode Rm L Q)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b1111100000111111110100#22 : (BitVec 22))) : Bool) : Bool), 524, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        (decode_ld64b_aarch64_instrs_memory_atomicops_ld_acc
          Rt Rn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b111000#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000000#6 : (BitVec 6)))))) : Bool) : Bool), 525, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let opc := (BitVec.slice __opcode 12 3)
        let Rs := (BitVec.slice __opcode 16 5)
        let R := (BitVec.slice __opcode 22 1)
        let A := (BitVec.slice __opcode 23 1)
        let size := (BitVec.slice __opcode 30 2)
        (decode_ldadd_aarch64_instrs_memory_atomicops_ld
          Rt Rn opc Rs R A size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x38#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000000#6 : (BitVec 6))))) : Bool) : Bool), 526, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let opc := (BitVec.slice __opcode 12 3)
        let Rs := (BitVec.slice __opcode 16 5)
        let R := (BitVec.slice __opcode 22 1)
        let A := (BitVec.slice __opcode 23 1)
        let size := (BitVec.slice __opcode 30 2)
        (decode_ldaddb_aarch64_instrs_memory_atomicops_ld
          Rt Rn opc Rs R A size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x78#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000000#6 : (BitVec 6))))) : Bool) : Bool), 527, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let opc := (BitVec.slice __opcode 12 3)
        let Rs := (BitVec.slice __opcode 16 5)
        let R := (BitVec.slice __opcode 22 1)
        let A := (BitVec.slice __opcode 23 1)
        let size := (BitVec.slice __opcode 30 2)
        (decode_ldaddh_aarch64_instrs_memory_atomicops_ld
          Rt Rn opc Rs R A size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b111000#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000100#6 : (BitVec 6)))))) : Bool) : Bool), 528, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let opc :=
          (BitVec.slice __opcode 12 3)
        let Rs := (BitVec.slice __opcode 16 5)
        let R := (BitVec.slice __opcode 22 1)
        let A := (BitVec.slice __opcode 23 1)
        let size :=
          (BitVec.slice __opcode 30 2)
        (decode_ldclr_aarch64_instrs_memory_atomicops_ld
          Rt Rn opc Rs R A size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x38#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000100#6 : (BitVec 6))))) : Bool) : Bool), 529, (do
        let Rt :=
          (BitVec.slice __opcode 0 5)
        let Rn :=
          (BitVec.slice __opcode 5 5)
        let opc :=
          (BitVec.slice __opcode 12 3)
        let Rs :=
          (BitVec.slice __opcode 16 5)
        let R :=
          (BitVec.slice __opcode 22 1)
        let A :=
          (BitVec.slice __opcode 23 1)
        let size :=
          (BitVec.slice __opcode 30 2)
        (decode_ldclrb_aarch64_instrs_memory_atomicops_ld
          Rt Rn opc Rs R A size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x78#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000100#6 : (BitVec 6))))) : Bool) : Bool), 530, (do
        let Rt :=
          (BitVec.slice __opcode 0 5)
        let Rn :=
          (BitVec.slice __opcode 5 5)
        let opc :=
          (BitVec.slice __opcode 12 3)
        let Rs :=
          (BitVec.slice __opcode 16 5)
        let R :=
          (BitVec.slice __opcode 22 1)
        let A :=
          (BitVec.slice __opcode 23 1)
        let size :=
          (BitVec.slice __opcode 30 2)
        (decode_ldclrh_aarch64_instrs_memory_atomicops_ld
          Rt Rn opc Rs R A size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b111000#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001000#6 : (BitVec 6)))))) : Bool) : Bool), 531, (do
        let Rt :=
          (BitVec.slice __opcode 0
            5)
        let Rn :=
          (BitVec.slice __opcode 5
            5)
        let opc :=
          (BitVec.slice __opcode
            12 3)
        let Rs :=
          (BitVec.slice __opcode
            16 5)
        let R :=
          (BitVec.slice __opcode
            22 1)
        let A :=
          (BitVec.slice __opcode
            23 1)
        let size :=
          (BitVec.slice __opcode
            30 2)
        (decode_ldeor_aarch64_instrs_memory_atomicops_ld
          Rt Rn opc Rs R A size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x38#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001000#6 : (BitVec 6))))) : Bool) : Bool), 532, (do
        let Rt :=
          (BitVec.slice
            __opcode 0 5)
        let Rn :=
          (BitVec.slice
            __opcode 5 5)
        let opc :=
          (BitVec.slice
            __opcode 12 3)
        let Rs :=
          (BitVec.slice
            __opcode 16 5)
        let R :=
          (BitVec.slice
            __opcode 22 1)
        let A :=
          (BitVec.slice
            __opcode 23 1)
        let size :=
          (BitVec.slice
            __opcode 30 2)
        (decode_ldeorb_aarch64_instrs_memory_atomicops_ld
          Rt Rn opc Rs R A
          size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x78#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001000#6 : (BitVec 6))))) : Bool) : Bool), 533, (do
        let Rt :=
          (BitVec.slice
            __opcode 0 5)
        let Rn :=
          (BitVec.slice
            __opcode 5 5)
        let opc :=
          (BitVec.slice
            __opcode 12 3)
        let Rs :=
          (BitVec.slice
            __opcode 16 5)
        let R :=
          (BitVec.slice
            __opcode 22 1)
        let A :=
          (BitVec.slice
            __opcode 23 1)
        let size :=
          (BitVec.slice
            __opcode 30 2)
        (decode_ldeorh_aarch64_instrs_memory_atomicops_ld
          Rt Rn opc Rs R A
          size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b111000#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001100#6 : (BitVec 6)))))) : Bool) : Bool), 534, (do
        let Rt :=
          (BitVec.slice
            __opcode 0
            5)
        let Rn :=
          (BitVec.slice
            __opcode 5
            5)
        let opc :=
          (BitVec.slice
            __opcode
            12 3)
        let Rs :=
          (BitVec.slice
            __opcode
            16 5)
        let R :=
          (BitVec.slice
            __opcode
            22 1)
        let A :=
          (BitVec.slice
            __opcode
            23 1)
        let size :=
          (BitVec.slice
            __opcode
            30 2)
        (decode_ldset_aarch64_instrs_memory_atomicops_ld
          Rt Rn opc Rs
          R A size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x38#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001100#6 : (BitVec 6))))) : Bool) : Bool), 535, (do
        let Rt :=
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
            12 3)
        let Rs :=
          (BitVec.slice
            __opcode
            16 5)
        let R :=
          (BitVec.slice
            __opcode
            22 1)
        let A :=
          (BitVec.slice
            __opcode
            23 1)
        let size :=
          (BitVec.slice
            __opcode
            30 2)
        (decode_ldsetb_aarch64_instrs_memory_atomicops_ld
          Rt Rn
          opc Rs R
          A size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x78#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001100#6 : (BitVec 6))))) : Bool) : Bool), 536, (do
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
        let opc :=
          (BitVec.slice
            __opcode
            12
            3)
        let Rs :=
          (BitVec.slice
            __opcode
            16
            5)
        let R :=
          (BitVec.slice
            __opcode
            22
            1)
        let A :=
          (BitVec.slice
            __opcode
            23
            1)
        let size :=
          (BitVec.slice
            __opcode
            30
            2)
        (decode_ldseth_aarch64_instrs_memory_atomicops_ld
          Rt
          Rn
          opc
          Rs R
          A
          size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b111000#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b010000#6 : (BitVec 6)))))) : Bool) : Bool), 537, (do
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
        let opc :=
          (BitVec.slice
            __opcode
            12
            3)
        let Rs :=
          (BitVec.slice
            __opcode
            16
            5)
        let R :=
          (BitVec.slice
            __opcode
            22
            1)
        let A :=
          (BitVec.slice
            __opcode
            23
            1)
        let size :=
          (BitVec.slice
            __opcode
            30
            2)
        (decode_ldsmax_aarch64_instrs_memory_atomicops_ld
          Rt
          Rn
          opc
          Rs
          R
          A
          size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x38#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b010000#6 : (BitVec 6))))) : Bool) : Bool), 538, (do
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
        let opc :=
          (BitVec.slice
            __opcode
            12
            3)
        let Rs :=
          (BitVec.slice
            __opcode
            16
            5)
        let R :=
          (BitVec.slice
            __opcode
            22
            1)
        let A :=
          (BitVec.slice
            __opcode
            23
            1)
        let size :=
          (BitVec.slice
            __opcode
            30
            2)
        (decode_ldsmaxb_aarch64_instrs_memory_atomicops_ld
          Rt
          Rn
          opc
          Rs
          R
          A
          size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x78#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b010000#6 : (BitVec 6))))) : Bool) : Bool), 539, (do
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
        let opc :=
          (BitVec.slice
            __opcode
            12
            3)
        let Rs :=
          (BitVec.slice
            __opcode
            16
            5)
        let R :=
          (BitVec.slice
            __opcode
            22
            1)
        let A :=
          (BitVec.slice
            __opcode
            23
            1)
        let size :=
          (BitVec.slice
            __opcode
            30
            2)
        (decode_ldsmaxh_aarch64_instrs_memory_atomicops_ld
          Rt
          Rn
          opc
          Rs
          R
          A
          size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b111000#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b010100#6 : (BitVec 6)))))) : Bool) : Bool), 540, (do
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
        let opc :=
          (BitVec.slice
            __opcode
            12
            3)
        let Rs :=
          (BitVec.slice
            __opcode
            16
            5)
        let R :=
          (BitVec.slice
            __opcode
            22
            1)
        let A :=
          (BitVec.slice
            __opcode
            23
            1)
        let size :=
          (BitVec.slice
            __opcode
            30
            2)
        (decode_ldsmin_aarch64_instrs_memory_atomicops_ld
          Rt
          Rn
          opc
          Rs
          R
          A
          size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x38#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b010100#6 : (BitVec 6))))) : Bool) : Bool), 541, (do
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
        let opc :=
          (BitVec.slice
            __opcode
            12
            3)
        let Rs :=
          (BitVec.slice
            __opcode
            16
            5)
        let R :=
          (BitVec.slice
            __opcode
            22
            1)
        let A :=
          (BitVec.slice
            __opcode
            23
            1)
        let size :=
          (BitVec.slice
            __opcode
            30
            2)
        (decode_ldsminb_aarch64_instrs_memory_atomicops_ld
          Rt
          Rn
          opc
          Rs
          R
          A
          size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x78#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b010100#6 : (BitVec 6))))) : Bool) : Bool), 542, (do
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
        let opc :=
          (BitVec.slice
            __opcode
            12
            3)
        let Rs :=
          (BitVec.slice
            __opcode
            16
            5)
        let R :=
          (BitVec.slice
            __opcode
            22
            1)
        let A :=
          (BitVec.slice
            __opcode
            23
            1)
        let size :=
          (BitVec.slice
            __opcode
            30
            2)
        (decode_ldsminh_aarch64_instrs_memory_atomicops_ld
          Rt
          Rn
          opc
          Rs
          R
          A
          size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b111000#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b011000#6 : (BitVec 6)))))) : Bool) : Bool), 543, (do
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
        let opc :=
          (BitVec.slice
            __opcode
            12
            3)
        let Rs :=
          (BitVec.slice
            __opcode
            16
            5)
        let R :=
          (BitVec.slice
            __opcode
            22
            1)
        let A :=
          (BitVec.slice
            __opcode
            23
            1)
        let size :=
          (BitVec.slice
            __opcode
            30
            2)
        (decode_ldumax_aarch64_instrs_memory_atomicops_ld
          Rt
          Rn
          opc
          Rs
          R
          A
          size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x38#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b011000#6 : (BitVec 6))))) : Bool) : Bool), 544, (do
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
        let opc :=
          (BitVec.slice
            __opcode
            12
            3)
        let Rs :=
          (BitVec.slice
            __opcode
            16
            5)
        let R :=
          (BitVec.slice
            __opcode
            22
            1)
        let A :=
          (BitVec.slice
            __opcode
            23
            1)
        let size :=
          (BitVec.slice
            __opcode
            30
            2)
        (decode_ldumaxb_aarch64_instrs_memory_atomicops_ld
          Rt
          Rn
          opc
          Rs
          R
          A
          size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x78#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b011000#6 : (BitVec 6))))) : Bool) : Bool), 545, (do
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
        let opc :=
          (BitVec.slice
            __opcode
            12
            3)
        let Rs :=
          (BitVec.slice
            __opcode
            16
            5)
        let R :=
          (BitVec.slice
            __opcode
            22
            1)
        let A :=
          (BitVec.slice
            __opcode
            23
            1)
        let size :=
          (BitVec.slice
            __opcode
            30
            2)
        (decode_ldumaxh_aarch64_instrs_memory_atomicops_ld
          Rt
          Rn
          opc
          Rs
          R
          A
          size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b111000#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b011100#6 : (BitVec 6)))))) : Bool) : Bool), 546, (do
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
        let opc :=
          (BitVec.slice
            __opcode
            12
            3)
        let Rs :=
          (BitVec.slice
            __opcode
            16
            5)
        let R :=
          (BitVec.slice
            __opcode
            22
            1)
        let A :=
          (BitVec.slice
            __opcode
            23
            1)
        let size :=
          (BitVec.slice
            __opcode
            30
            2)
        (decode_ldumin_aarch64_instrs_memory_atomicops_ld
          Rt
          Rn
          opc
          Rs
          R
          A
          size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x38#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b011100#6 : (BitVec 6))))) : Bool) : Bool), 547, (do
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
        let opc :=
          (BitVec.slice
            __opcode
            12
            3)
        let Rs :=
          (BitVec.slice
            __opcode
            16
            5)
        let R :=
          (BitVec.slice
            __opcode
            22
            1)
        let A :=
          (BitVec.slice
            __opcode
            23
            1)
        let size :=
          (BitVec.slice
            __opcode
            30
            2)
        (decode_lduminb_aarch64_instrs_memory_atomicops_ld
          Rt
          Rn
          opc
          Rs
          R
          A
          size)
        (pure false))⟩ ]

end
end IsaWitness.Std.Cycle.RegistryV2.Model
