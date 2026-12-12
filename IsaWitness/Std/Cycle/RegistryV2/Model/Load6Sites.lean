/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Site
public import ArmFull.Fn.M1508

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.exception

def load6Sites (__opcode : BitVec 32) : List (Site Bool) := [
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 29 22)) == (0xE4#8 : (BitVec 8)))) : Bool) : Bool), 648, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let imm12 := (BitVec.slice __opcode 10 12)
        let opc := (BitVec.slice __opcode 22 2)
        let size := (BitVec.slice __opcode 30 2)
        (decode_str_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned Rt Rn imm12 opc
          size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b00111000000#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b01#2 : (BitVec 2)))) : Bool) : Bool), 649, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let imm9 := (BitVec.slice __opcode 12 9)
        let opc := (BitVec.slice __opcode 22 2)
        let size := (BitVec.slice __opcode 30 2)
        (decode_strb_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx Rt Rn imm9
          opc size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b00111000000#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b11#2 : (BitVec 2)))) : Bool) : Bool), 650, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let imm9 := (BitVec.slice __opcode 12 9)
        let opc := (BitVec.slice __opcode 22 2)
        let size := (BitVec.slice __opcode 30 2)
        (decode_strb_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx Rt Rn
          imm9 opc size)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 10) (Sail.BitVec.extractLsb __opcode 31 22)) == (0b0011100100#10 : (BitVec 10))) : Bool) : Bool), 651, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let imm12 := (BitVec.slice __opcode 10 12)
        let opc := (BitVec.slice __opcode 22 2)
        let size := (BitVec.slice __opcode 30 2)
        (decode_strb_imm_aarch64_instrs_memory_single_general_immediate_unsigned Rt Rn
          imm12 opc size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01111000000#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b01#2 : (BitVec 2)))) : Bool) : Bool), 652, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let imm9 := (BitVec.slice __opcode 12 9)
        let opc := (BitVec.slice __opcode 22 2)
        let size := (BitVec.slice __opcode 30 2)
        (decode_strh_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx
          Rt Rn imm9 opc size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01111000000#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b11#2 : (BitVec 2)))) : Bool) : Bool), 653, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let imm9 := (BitVec.slice __opcode 12 9)
        let opc := (BitVec.slice __opcode 22 2)
        let size := (BitVec.slice __opcode 30 2)
        (decode_strh_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx
          Rt Rn imm9 opc size)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 10) (Sail.BitVec.extractLsb __opcode 31 22)) == (0b0111100100#10 : (BitVec 10))) : Bool) : Bool), 654, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let imm12 := (BitVec.slice __opcode 10 12)
        let opc := (BitVec.slice __opcode 22 2)
        let size := (BitVec.slice __opcode 30 2)
        (decode_strh_imm_aarch64_instrs_memory_single_general_immediate_unsigned
          Rt Rn imm12 opc size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 29 21)) == (0b111000011#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b10#2 : (BitVec 2))))) : Bool) : Bool), 655, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let S := (BitVec.slice __opcode 12 1)
        let option_name := (BitVec.slice __opcode 13 3)
        let Rm := (BitVec.slice __opcode 16 5)
        let opc := (BitVec.slice __opcode 22 2)
        let size := (BitVec.slice __opcode 30 2)
        (decode_ldr_reg_gen_aarch64_instrs_memory_single_general_register
          Rt Rn S option_name Rm opc size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b00111000011#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b10#2 : (BitVec 2)))) : Bool) : Bool), 656, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let S := (BitVec.slice __opcode 12 1)
        let option_name := (BitVec.slice __opcode 13 3)
        let Rm := (BitVec.slice __opcode 16 5)
        let opc := (BitVec.slice __opcode 22 2)
        let size := (BitVec.slice __opcode 30 2)
        (decode_ldrb_reg_aarch64_instrs_memory_single_general_register
          Rt Rn S option_name Rm opc size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01111000011#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b10#2 : (BitVec 2)))) : Bool) : Bool), 657, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let S := (BitVec.slice __opcode 12 1)
        let option_name := (BitVec.slice __opcode 13 3)
        let Rm := (BitVec.slice __opcode 16 5)
        let opc := (BitVec.slice __opcode 22 2)
        let size := (BitVec.slice __opcode 30 2)
        (decode_ldrh_reg_aarch64_instrs_memory_single_general_register
          Rt Rn S option_name Rm opc size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b001110001#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b10#2 : (BitVec 2))))) : Bool) : Bool), 658, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let S := (BitVec.slice __opcode 12 1)
        let option_name := (BitVec.slice __opcode 13 3)
        let Rm := (BitVec.slice __opcode 16 5)
        let opc := (BitVec.slice __opcode 22 2)
        let size := (BitVec.slice __opcode 30 2)
        (decode_ldrsb_reg_aarch64_instrs_memory_single_general_register
          Rt Rn S option_name Rm opc size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b011110001#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b10#2 : (BitVec 2))))) : Bool) : Bool), 659, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let S := (BitVec.slice __opcode 12 1)
        let option_name := (BitVec.slice __opcode 13 3)
        let Rm := (BitVec.slice __opcode 16 5)
        let opc := (BitVec.slice __opcode 22 2)
        let size := (BitVec.slice __opcode 30 2)
        (decode_ldrsh_reg_aarch64_instrs_memory_single_general_register
          Rt Rn S option_name Rm opc size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10111000101#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b10#2 : (BitVec 2)))) : Bool) : Bool), 660, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let S := (BitVec.slice __opcode 12 1)
        let option_name :=
          (BitVec.slice __opcode 13 3)
        let Rm := (BitVec.slice __opcode 16 5)
        let opc := (BitVec.slice __opcode 22 2)
        let size := (BitVec.slice __opcode 30 2)
        (decode_ldrsw_reg_aarch64_instrs_memory_single_general_register
          Rt Rn S option_name Rm opc size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11111000101#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 14 14)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b10#2 : (BitVec 2))))) : Bool) : Bool) && ((let b__0 := (BitVec.slice __opcode 0 5); ((! (if (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb b__0 4 3)) == (0b11#2 : (BitVec 2))) : Bool) then true else false : Bool)) : Bool)) : Bool), 661, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let S := (BitVec.slice __opcode 12 1)
        let option_name :=
          (BitVec.slice __opcode 13 3)
        let Rm := (BitVec.slice __opcode 16 5)
        let opc := (BitVec.slice __opcode 22 2)
        let size := (BitVec.slice __opcode 30 2)
        (decode_prfm_reg_aarch64_instrs_memory_single_general_register
          Rt Rn S option_name Rm opc size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 29 21)) == (0b111000001#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b10#2 : (BitVec 2))))) : Bool) : Bool), 662, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let S := (BitVec.slice __opcode 12 1)
        let option_name :=
          (BitVec.slice __opcode 13 3)
        let Rm := (BitVec.slice __opcode 16 5)
        let opc :=
          (BitVec.slice __opcode 22 2)
        let size :=
          (BitVec.slice __opcode 30 2)
        (decode_str_reg_gen_aarch64_instrs_memory_single_general_register
          Rt Rn S option_name Rm opc size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b00111000001#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b10#2 : (BitVec 2)))) : Bool) : Bool), 663, (do
        let Rt :=
          (BitVec.slice __opcode 0 5)
        let Rn :=
          (BitVec.slice __opcode 5 5)
        let S :=
          (BitVec.slice __opcode 12 1)
        let option_name :=
          (BitVec.slice __opcode 13 3)
        let Rm :=
          (BitVec.slice __opcode 16 5)
        let opc :=
          (BitVec.slice __opcode 22 2)
        let size :=
          (BitVec.slice __opcode 30 2)
        (decode_strb_reg_aarch64_instrs_memory_single_general_register
          Rt Rn S option_name Rm opc size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01111000001#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b10#2 : (BitVec 2)))) : Bool) : Bool), 664, (do
        let Rt :=
          (BitVec.slice __opcode 0 5)
        let Rn :=
          (BitVec.slice __opcode 5 5)
        let S :=
          (BitVec.slice __opcode 12 1)
        let option_name :=
          (BitVec.slice __opcode 13 3)
        let Rm :=
          (BitVec.slice __opcode 16 5)
        let opc :=
          (BitVec.slice __opcode 22 2)
        let size :=
          (BitVec.slice __opcode 30 2)
        (decode_strh_reg_aarch64_instrs_memory_single_general_register
          Rt Rn S option_name Rm opc
          size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b111100#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 22 21)) == (0b11#2 : (BitVec 2))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b10#2 : (BitVec 2))))) : Bool) : Bool), 665, (do
        let Rt :=
          (BitVec.slice __opcode 0
            5)
        let Rn :=
          (BitVec.slice __opcode 5
            5)
        let S :=
          (BitVec.slice __opcode
            12 1)
        let option_name :=
          (BitVec.slice __opcode
            13 3)
        let Rm :=
          (BitVec.slice __opcode
            16 5)
        let opc :=
          (BitVec.slice __opcode
            22 2)
        let size :=
          (BitVec.slice __opcode
            30 2)
        (decode_ldr_reg_fpsimd_aarch64_instrs_memory_single_simdfp_register
          Rt Rn S option_name Rm
          opc size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b111100#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 22 21)) == (0b01#2 : (BitVec 2))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b10#2 : (BitVec 2))))) : Bool) : Bool), 666, (do
        let Rt :=
          (BitVec.slice
            __opcode 0 5)
        let Rn :=
          (BitVec.slice
            __opcode 5 5)
        let S :=
          (BitVec.slice
            __opcode 12 1)
        let option_name :=
          (BitVec.slice
            __opcode 13 3)
        let Rm :=
          (BitVec.slice
            __opcode 16 5)
        let opc :=
          (BitVec.slice
            __opcode 22 2)
        let size :=
          (BitVec.slice
            __opcode 30 2)
        (decode_str_reg_fpsimd_aarch64_instrs_memory_single_simdfp_register
          Rt Rn S option_name
          Rm opc size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0xF8#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 10 10)) == (1#1 : (BitVec 1))))) : Bool) : Bool), 667, (do
        let Rt :=
          (BitVec.slice
            __opcode 0 5)
        let Rn :=
          (BitVec.slice
            __opcode 5 5)
        let W :=
          (BitVec.slice
            __opcode 11 1)
        let imm9 :=
          (BitVec.slice
            __opcode 12 9)
        let S :=
          (BitVec.slice
            __opcode 22 1)
        let M :=
          (BitVec.slice
            __opcode 23 1)
        let size :=
          (BitVec.slice
            __opcode 30 2)
        (decode_ldra_aarch64_instrs_memory_single_general_immediate_signed_pac
          Rt Rn W imm9 S M
          size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x19#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001100#6 : (BitVec 6))))) : Bool) : Bool), 668, (do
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
        let o3 :=
          (BitVec.slice
            __opcode
            15 1)
        let Rt2 :=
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
        let S :=
          (BitVec.slice
            __opcode
            30 1)
        (decode_ldsetp_aarch64_instrs_memory_atomicops_ld_128_ldsetp
          Rt Rn opc o3
          Rt2 R A S)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 29 21)) == (0b111000010#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b10#2 : (BitVec 2))))) : Bool) : Bool), 669, (do
        let Rt :=
          (BitVec.slice
            __opcode
            0 5)
        let Rn :=
          (BitVec.slice
            __opcode
            5 5)
        let imm9 :=
          (BitVec.slice
            __opcode
            12 9)
        let opc :=
          (BitVec.slice
            __opcode
            22 2)
        let size :=
          (BitVec.slice
            __opcode
            30 2)
        (decode_ldtr_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv
          Rt Rn
          imm9 opc
          size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b00111000010#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b10#2 : (BitVec 2)))) : Bool) : Bool), 670, (do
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
        let imm9 :=
          (BitVec.slice
            __opcode
            12
            9)
        let opc :=
          (BitVec.slice
            __opcode
            22
            2)
        let size :=
          (BitVec.slice
            __opcode
            30
            2)
        (decode_ldtrb_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv
          Rt
          Rn
          imm9
          opc
          size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01111000010#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b10#2 : (BitVec 2)))) : Bool) : Bool), 671, (do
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
        let imm9 :=
          (BitVec.slice
            __opcode
            12
            9)
        let opc :=
          (BitVec.slice
            __opcode
            22
            2)
        let size :=
          (BitVec.slice
            __opcode
            30
            2)
        (decode_ldtrh_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv
          Rt
          Rn
          imm9
          opc
          size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b001110001#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b10#2 : (BitVec 2))))) : Bool) : Bool), 672, (do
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
        let imm9 :=
          (BitVec.slice
            __opcode
            12
            9)
        let opc :=
          (BitVec.slice
            __opcode
            22
            2)
        let size :=
          (BitVec.slice
            __opcode
            30
            2)
        (decode_ldtrsb_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv
          Rt
          Rn
          imm9
          opc
          size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b011110001#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b10#2 : (BitVec 2))))) : Bool) : Bool), 673, (do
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
        let imm9 :=
          (BitVec.slice
            __opcode
            12
            9)
        let opc :=
          (BitVec.slice
            __opcode
            22
            2)
        let size :=
          (BitVec.slice
            __opcode
            30
            2)
        (decode_ldtrsh_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv
          Rt
          Rn
          imm9
          opc
          size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10111000100#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b10#2 : (BitVec 2)))) : Bool) : Bool), 674, (do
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
        let imm9 :=
          (BitVec.slice
            __opcode
            12
            9)
        let opc :=
          (BitVec.slice
            __opcode
            22
            2)
        let size :=
          (BitVec.slice
            __opcode
            30
            2)
        (decode_ldtrsw_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv
          Rt
          Rn
          imm9
          opc
          size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 29 21)) == (0b111000000#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b10#2 : (BitVec 2))))) : Bool) : Bool), 675, (do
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
        let imm9 :=
          (BitVec.slice
            __opcode
            12
            9)
        let opc :=
          (BitVec.slice
            __opcode
            22
            2)
        let size :=
          (BitVec.slice
            __opcode
            30
            2)
        (decode_sttr_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv
          Rt
          Rn
          imm9
          opc
          size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b00111000000#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b10#2 : (BitVec 2)))) : Bool) : Bool), 676, (do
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
        let imm9 :=
          (BitVec.slice
            __opcode
            12
            9)
        let opc :=
          (BitVec.slice
            __opcode
            22
            2)
        let size :=
          (BitVec.slice
            __opcode
            30
            2)
        (decode_sttrb_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv
          Rt
          Rn
          imm9
          opc
          size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01111000000#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b10#2 : (BitVec 2)))) : Bool) : Bool), 677, (do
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
        let imm9 :=
          (BitVec.slice
            __opcode
            12
            9)
        let opc :=
          (BitVec.slice
            __opcode
            22
            2)
        let size :=
          (BitVec.slice
            __opcode
            30
            2)
        (decode_sttrh_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv
          Rt
          Rn
          imm9
          opc
          size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b111100#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 22 21)) == (0b10#2 : (BitVec 2))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b00#2 : (BitVec 2))))) : Bool) : Bool), 678, (do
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
        let imm9 :=
          (BitVec.slice
            __opcode
            12
            9)
        let opc :=
          (BitVec.slice
            __opcode
            22
            2)
        let size :=
          (BitVec.slice
            __opcode
            30
            2)
        (decode_ldur_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_normal
          Rt
          Rn
          imm9
          opc
          size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b111100#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 22 21)) == (0b00#2 : (BitVec 2))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b00#2 : (BitVec 2))))) : Bool) : Bool), 679, (do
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
        let imm9 :=
          (BitVec.slice
            __opcode
            12
            9)
        let opc :=
          (BitVec.slice
            __opcode
            22
            2)
        let size :=
          (BitVec.slice
            __opcode
            30
            2)
        (decode_stur_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_normal
          Rt
          Rn
          imm9
          opc
          size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 29 21)) == (0b111000010#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b00#2 : (BitVec 2))))) : Bool) : Bool), 680, (do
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
        let imm9 :=
          (BitVec.slice
            __opcode
            12
            9)
        let opc :=
          (BitVec.slice
            __opcode
            22
            2)
        let size :=
          (BitVec.slice
            __opcode
            30
            2)
        (decode_ldur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_normal
          Rt
          Rn
          imm9
          opc
          size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b00111000010#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b00#2 : (BitVec 2)))) : Bool) : Bool), 681, (do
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
        let imm9 :=
          (BitVec.slice
            __opcode
            12
            9)
        let opc :=
          (BitVec.slice
            __opcode
            22
            2)
        let size :=
          (BitVec.slice
            __opcode
            30
            2)
        (decode_ldurb_aarch64_instrs_memory_single_general_immediate_signed_offset_normal
          Rt
          Rn
          imm9
          opc
          size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01111000010#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b00#2 : (BitVec 2)))) : Bool) : Bool), 682, (do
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
        let imm9 :=
          (BitVec.slice
            __opcode
            12
            9)
        let opc :=
          (BitVec.slice
            __opcode
            22
            2)
        let size :=
          (BitVec.slice
            __opcode
            30
            2)
        (decode_ldurh_aarch64_instrs_memory_single_general_immediate_signed_offset_normal
          Rt
          Rn
          imm9
          opc
          size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b001110001#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b00#2 : (BitVec 2))))) : Bool) : Bool), 683, (do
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
        let imm9 :=
          (BitVec.slice
            __opcode
            12
            9)
        let opc :=
          (BitVec.slice
            __opcode
            22
            2)
        let size :=
          (BitVec.slice
            __opcode
            30
            2)
        (decode_ldursb_aarch64_instrs_memory_single_general_immediate_signed_offset_normal
          Rt
          Rn
          imm9
          opc
          size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b011110001#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b00#2 : (BitVec 2))))) : Bool) : Bool), 684, (do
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
        let imm9 :=
          (BitVec.slice
            __opcode
            12
            9)
        let opc :=
          (BitVec.slice
            __opcode
            22
            2)
        let size :=
          (BitVec.slice
            __opcode
            30
            2)
        (decode_ldursh_aarch64_instrs_memory_single_general_immediate_signed_offset_normal
          Rt
          Rn
          imm9
          opc
          size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10111000100#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b00#2 : (BitVec 2)))) : Bool) : Bool), 685, (do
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
        let imm9 :=
          (BitVec.slice
            __opcode
            12
            9)
        let opc :=
          (BitVec.slice
            __opcode
            22
            2)
        let size :=
          (BitVec.slice
            __opcode
            30
            2)
        (decode_ldursw_aarch64_instrs_memory_single_general_immediate_signed_offset_normal
          Rt
          Rn
          imm9
          opc
          size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11111000100#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b00#2 : (BitVec 2)))) : Bool) : Bool), 686, (do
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
        let imm9 :=
          (BitVec.slice
            __opcode
            12
            9)
        let opc :=
          (BitVec.slice
            __opcode
            22
            2)
        let size :=
          (BitVec.slice
            __opcode
            30
            2)
        (decode_prfum_aarch64_instrs_memory_single_general_immediate_signed_offset_normal
          Rt
          Rn
          imm9
          opc
          size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 29 21)) == (0b111000000#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b00#2 : (BitVec 2))))) : Bool) : Bool), 687, (do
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
        let imm9 :=
          (BitVec.slice
            __opcode
            12
            9)
        let opc :=
          (BitVec.slice
            __opcode
            22
            2)
        let size :=
          (BitVec.slice
            __opcode
            30
            2)
        (decode_stur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_normal
          Rt
          Rn
          imm9
          opc
          size)
        (pure false))⟩ ]

end
end IsaWitness.Std.Cycle.RegistryV2.Model
