/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Site
public import ArmFull.Fn.M1507

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.exception

def load5Sites (__opcode : BitVec 32) : List (Site Bool) := [
    ⟨((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 29 22)) == (0xB0#8 : (BitVec 8))) : Bool) : Bool), 602, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let Rt2 := (BitVec.slice __opcode 10 5)
        let imm7 := (BitVec.slice __opcode 15 7)
        let L := (BitVec.slice __opcode 22 1)
        let opc := (BitVec.slice __opcode 30 2)
        (decode_stnp_fpsimd_aarch64_instrs_memory_pair_simdfp_no_alloc Rt Rn Rt2 imm7 L opc)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 29 22)) == (0xB3#8 : (BitVec 8))) : Bool) : Bool), 603, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let Rt2 := (BitVec.slice __opcode 10 5)
        let imm7 := (BitVec.slice __opcode 15 7)
        let L := (BitVec.slice __opcode 22 1)
        let opc := (BitVec.slice __opcode 30 2)
        (decode_ldp_fpsimd_aarch64_instrs_memory_pair_simdfp_post_idx Rt Rn Rt2 imm7 L opc)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 29 22)) == (0xB7#8 : (BitVec 8))) : Bool) : Bool), 604, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let Rt2 := (BitVec.slice __opcode 10 5)
        let imm7 := (BitVec.slice __opcode 15 7)
        let L := (BitVec.slice __opcode 22 1)
        let opc := (BitVec.slice __opcode 30 2)
        (decode_ldp_fpsimd_aarch64_instrs_memory_pair_simdfp_pre_idx Rt Rn Rt2 imm7 L opc)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 29 22)) == (0xB5#8 : (BitVec 8))) : Bool) : Bool), 605, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let Rt2 := (BitVec.slice __opcode 10 5)
        let imm7 := (BitVec.slice __opcode 15 7)
        let L := (BitVec.slice __opcode 22 1)
        let opc := (BitVec.slice __opcode 30 2)
        (decode_ldp_fpsimd_aarch64_instrs_memory_pair_simdfp_offset Rt Rn Rt2 imm7 L opc)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 29 22)) == (0xB2#8 : (BitVec 8))) : Bool) : Bool), 606, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let Rt2 := (BitVec.slice __opcode 10 5)
        let imm7 := (BitVec.slice __opcode 15 7)
        let L := (BitVec.slice __opcode 22 1)
        let opc := (BitVec.slice __opcode 30 2)
        (decode_stp_fpsimd_aarch64_instrs_memory_pair_simdfp_post_idx Rt Rn Rt2 imm7 L
          opc)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 29 22)) == (0xB6#8 : (BitVec 8))) : Bool) : Bool), 607, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let Rt2 := (BitVec.slice __opcode 10 5)
        let imm7 := (BitVec.slice __opcode 15 7)
        let L := (BitVec.slice __opcode 22 1)
        let opc := (BitVec.slice __opcode 30 2)
        (decode_stp_fpsimd_aarch64_instrs_memory_pair_simdfp_pre_idx Rt Rn Rt2
          imm7 L opc)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 29 22)) == (0xB4#8 : (BitVec 8))) : Bool) : Bool), 608, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let Rt2 := (BitVec.slice __opcode 10 5)
        let imm7 := (BitVec.slice __opcode 15 7)
        let L := (BitVec.slice __opcode 22 1)
        let opc := (BitVec.slice __opcode 30 2)
        (decode_stp_fpsimd_aarch64_instrs_memory_pair_simdfp_offset Rt Rn Rt2
          imm7 L opc)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 30 22)) == (0b010100011#9 : (BitVec 9))) : Bool) : Bool), 609, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let Rt2 := (BitVec.slice __opcode 10 5)
        let imm7 := (BitVec.slice __opcode 15 7)
        let L := (BitVec.slice __opcode 22 1)
        let opc := (BitVec.slice __opcode 30 2)
        (decode_ldp_gen_aarch64_instrs_memory_pair_general_post_idx Rt Rn
          Rt2 imm7 L opc)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 30 22)) == (0b010100111#9 : (BitVec 9))) : Bool) : Bool), 610, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let Rt2 := (BitVec.slice __opcode 10 5)
        let imm7 := (BitVec.slice __opcode 15 7)
        let L := (BitVec.slice __opcode 22 1)
        let opc := (BitVec.slice __opcode 30 2)
        (decode_ldp_gen_aarch64_instrs_memory_pair_general_pre_idx Rt
          Rn Rt2 imm7 L opc)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 30 22)) == (0b010100101#9 : (BitVec 9))) : Bool) : Bool), 611, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let Rt2 := (BitVec.slice __opcode 10 5)
        let imm7 := (BitVec.slice __opcode 15 7)
        let L := (BitVec.slice __opcode 22 1)
        let opc := (BitVec.slice __opcode 30 2)
        (decode_ldp_gen_aarch64_instrs_memory_pair_general_offset
          Rt Rn Rt2 imm7 L opc)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 10) (Sail.BitVec.extractLsb __opcode 31 22)) == (0b0110100011#10 : (BitVec 10))) : Bool) : Bool), 612, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let Rt2 := (BitVec.slice __opcode 10 5)
        let imm7 := (BitVec.slice __opcode 15 7)
        let L := (BitVec.slice __opcode 22 1)
        let opc := (BitVec.slice __opcode 30 2)
        (decode_ldpsw_aarch64_instrs_memory_pair_general_post_idx
          Rt Rn Rt2 imm7 L opc)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 10) (Sail.BitVec.extractLsb __opcode 31 22)) == (0b0110100111#10 : (BitVec 10))) : Bool) : Bool), 613, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let Rt2 := (BitVec.slice __opcode 10 5)
        let imm7 := (BitVec.slice __opcode 15 7)
        let L := (BitVec.slice __opcode 22 1)
        let opc := (BitVec.slice __opcode 30 2)
        (decode_ldpsw_aarch64_instrs_memory_pair_general_pre_idx
          Rt Rn Rt2 imm7 L opc)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 10) (Sail.BitVec.extractLsb __opcode 31 22)) == (0b0110100101#10 : (BitVec 10))) : Bool) : Bool), 614, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let Rt2 := (BitVec.slice __opcode 10 5)
        let imm7 := (BitVec.slice __opcode 15 7)
        let L := (BitVec.slice __opcode 22 1)
        let opc := (BitVec.slice __opcode 30 2)
        (decode_ldpsw_aarch64_instrs_memory_pair_general_offset
          Rt Rn Rt2 imm7 L opc)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 30 22)) == (0b010100010#9 : (BitVec 9))) : Bool) : Bool), 615, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let Rt2 := (BitVec.slice __opcode 10 5)
        let imm7 := (BitVec.slice __opcode 15 7)
        let L := (BitVec.slice __opcode 22 1)
        let opc := (BitVec.slice __opcode 30 2)
        (decode_stp_gen_aarch64_instrs_memory_pair_general_post_idx
          Rt Rn Rt2 imm7 L opc)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 30 22)) == (0b010100110#9 : (BitVec 9))) : Bool) : Bool), 616, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let Rt2 :=
          (BitVec.slice __opcode 10 5)
        let imm7 :=
          (BitVec.slice __opcode 15 7)
        let L := (BitVec.slice __opcode 22 1)
        let opc :=
          (BitVec.slice __opcode 30 2)
        (decode_stp_gen_aarch64_instrs_memory_pair_general_pre_idx
          Rt Rn Rt2 imm7 L opc)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 30 22)) == (0b010100100#9 : (BitVec 9))) : Bool) : Bool), 617, (do
        let Rt :=
          (BitVec.slice __opcode 0 5)
        let Rn :=
          (BitVec.slice __opcode 5 5)
        let Rt2 :=
          (BitVec.slice __opcode 10 5)
        let imm7 :=
          (BitVec.slice __opcode 15 7)
        let L :=
          (BitVec.slice __opcode 22 1)
        let opc :=
          (BitVec.slice __opcode 30 2)
        (decode_stp_gen_aarch64_instrs_memory_pair_general_offset
          Rt Rn Rt2 imm7 L opc)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b111100#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 22 21)) == (0b10#2 : (BitVec 2))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b01#2 : (BitVec 2))))) : Bool) : Bool), 618, (do
        let Rt :=
          (BitVec.slice __opcode 0 5)
        let Rn :=
          (BitVec.slice __opcode 5 5)
        let imm9 :=
          (BitVec.slice __opcode 12 9)
        let opc :=
          (BitVec.slice __opcode 22 2)
        let size :=
          (BitVec.slice __opcode 30 2)
        (decode_ldr_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_post_idx
          Rt Rn imm9 opc size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b111100#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 22 21)) == (0b10#2 : (BitVec 2))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b11#2 : (BitVec 2))))) : Bool) : Bool), 619, (do
        let Rt :=
          (BitVec.slice __opcode 0
            5)
        let Rn :=
          (BitVec.slice __opcode 5
            5)
        let imm9 :=
          (BitVec.slice __opcode
            12 9)
        let opc :=
          (BitVec.slice __opcode
            22 2)
        let size :=
          (BitVec.slice __opcode
            30 2)
        (decode_ldr_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_pre_idx
          Rt Rn imm9 opc size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b111101#6 : (BitVec 6))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 22 22)) == (1#1 : (BitVec 1)))) : Bool) : Bool), 620, (do
        let Rt :=
          (BitVec.slice
            __opcode 0 5)
        let Rn :=
          (BitVec.slice
            __opcode 5 5)
        let imm12 :=
          (BitVec.slice
            __opcode 10 12)
        let opc :=
          (BitVec.slice
            __opcode 22 2)
        let size :=
          (BitVec.slice
            __opcode 30 2)
        (decode_ldr_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_unsigned
          Rt Rn imm12 opc size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b111100#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 22 21)) == (0b00#2 : (BitVec 2))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b01#2 : (BitVec 2))))) : Bool) : Bool), 621, (do
        let Rt :=
          (BitVec.slice
            __opcode 0 5)
        let Rn :=
          (BitVec.slice
            __opcode 5 5)
        let imm9 :=
          (BitVec.slice
            __opcode 12 9)
        let opc :=
          (BitVec.slice
            __opcode 22 2)
        let size :=
          (BitVec.slice
            __opcode 30 2)
        (decode_str_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_post_idx
          Rt Rn imm9 opc
          size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b111100#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 22 21)) == (0b00#2 : (BitVec 2))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b11#2 : (BitVec 2))))) : Bool) : Bool), 622, (do
        let Rt :=
          (BitVec.slice
            __opcode 0
            5)
        let Rn :=
          (BitVec.slice
            __opcode 5
            5)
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
        (decode_str_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_pre_idx
          Rt Rn imm9
          opc size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b111101#6 : (BitVec 6))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 22 22)) == (0#1 : (BitVec 1)))) : Bool) : Bool), 623, (do
        let Rt :=
          (BitVec.slice
            __opcode
            0 5)
        let Rn :=
          (BitVec.slice
            __opcode
            5 5)
        let imm12 :=
          (BitVec.slice
            __opcode
            10 12)
        let opc :=
          (BitVec.slice
            __opcode
            22 2)
        let size :=
          (BitVec.slice
            __opcode
            30 2)
        (decode_str_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_unsigned
          Rt Rn
          imm12
          opc size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b011000#6 : (BitVec 6)))) : Bool) : Bool), 624, (do
        let Rt :=
          (BitVec.slice
            __opcode
            0
            5)
        let imm19 :=
          (BitVec.slice
            __opcode
            5
            19)
        let opc :=
          (BitVec.slice
            __opcode
            30
            2)
        (decode_ldr_lit_gen_aarch64_instrs_memory_literal_general
          Rt
          imm19
          opc)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x98#8 : (BitVec 8))) : Bool) : Bool), 625, (do
        let Rt :=
          (BitVec.slice
            __opcode
            0
            5)
        let imm19 :=
          (BitVec.slice
            __opcode
            5
            19)
        let opc :=
          (BitVec.slice
            __opcode
            30
            2)
        (decode_ldrsw_lit_aarch64_instrs_memory_literal_general
          Rt
          imm19
          opc)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0xD8#8 : (BitVec 8))) : Bool) : Bool), 626, (do
        let Rt :=
          (BitVec.slice
            __opcode
            0
            5)
        let imm19 :=
          (BitVec.slice
            __opcode
            5
            19)
        let opc :=
          (BitVec.slice
            __opcode
            30
            2)
        (decode_prfm_lit_aarch64_instrs_memory_literal_general
          Rt
          imm19
          opc)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b011100#6 : (BitVec 6))) : Bool) : Bool), 627, (do
        let Rt :=
          (BitVec.slice
            __opcode
            0
            5)
        let imm19 :=
          (BitVec.slice
            __opcode
            5
            19)
        let opc :=
          (BitVec.slice
            __opcode
            30
            2)
        (decode_ldr_lit_fpsimd_aarch64_instrs_memory_literal_simdfp
          Rt
          imm19
          opc)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 29 21)) == (0b111000010#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b01#2 : (BitVec 2))))) : Bool) : Bool), 628, (do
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
        (decode_ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_post_idx
          Rt
          Rn
          imm9
          opc
          size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 29 21)) == (0b111000010#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b11#2 : (BitVec 2))))) : Bool) : Bool), 629, (do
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
        (decode_ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_pre_idx
          Rt
          Rn
          imm9
          opc
          size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 29 22)) == (0xE5#8 : (BitVec 8)))) : Bool) : Bool), 630, (do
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
        let imm12 :=
          (BitVec.slice
            __opcode
            10
            12)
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
        (decode_ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned
          Rt
          Rn
          imm12
          opc
          size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b00111000010#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b01#2 : (BitVec 2)))) : Bool) : Bool), 631, (do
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
        (decode_ldrb_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx
          Rt
          Rn
          imm9
          opc
          size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b00111000010#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b11#2 : (BitVec 2)))) : Bool) : Bool), 632, (do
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
        (decode_ldrb_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx
          Rt
          Rn
          imm9
          opc
          size)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 10) (Sail.BitVec.extractLsb __opcode 31 22)) == (0b0011100101#10 : (BitVec 10))) : Bool) : Bool), 633, (do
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
        let imm12 :=
          (BitVec.slice
            __opcode
            10
            12)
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
        (decode_ldrb_imm_aarch64_instrs_memory_single_general_immediate_unsigned
          Rt
          Rn
          imm12
          opc
          size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01111000010#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b01#2 : (BitVec 2)))) : Bool) : Bool), 634, (do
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
        (decode_ldrh_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx
          Rt
          Rn
          imm9
          opc
          size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01111000010#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b11#2 : (BitVec 2)))) : Bool) : Bool), 635, (do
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
        (decode_ldrh_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx
          Rt
          Rn
          imm9
          opc
          size)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 10) (Sail.BitVec.extractLsb __opcode 31 22)) == (0b0111100101#10 : (BitVec 10))) : Bool) : Bool), 636, (do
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
        let imm12 :=
          (BitVec.slice
            __opcode
            10
            12)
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
        (decode_ldrh_imm_aarch64_instrs_memory_single_general_immediate_unsigned
          Rt
          Rn
          imm12
          opc
          size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b001110001#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b01#2 : (BitVec 2))))) : Bool) : Bool), 637, (do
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
        (decode_ldrsb_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx
          Rt
          Rn
          imm9
          opc
          size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b001110001#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b11#2 : (BitVec 2))))) : Bool) : Bool), 638, (do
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
        (decode_ldrsb_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx
          Rt
          Rn
          imm9
          opc
          size)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b001110011#9 : (BitVec 9))) : Bool) : Bool), 639, (do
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
        let imm12 :=
          (BitVec.slice
            __opcode
            10
            12)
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
        (decode_ldrsb_imm_aarch64_instrs_memory_single_general_immediate_unsigned
          Rt
          Rn
          imm12
          opc
          size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b011110001#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b01#2 : (BitVec 2))))) : Bool) : Bool), 640, (do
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
        (decode_ldrsh_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx
          Rt
          Rn
          imm9
          opc
          size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b011110001#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b11#2 : (BitVec 2))))) : Bool) : Bool), 641, (do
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
        (decode_ldrsh_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx
          Rt
          Rn
          imm9
          opc
          size)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b011110011#9 : (BitVec 9))) : Bool) : Bool), 642, (do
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
        let imm12 :=
          (BitVec.slice
            __opcode
            10
            12)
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
        (decode_ldrsh_imm_aarch64_instrs_memory_single_general_immediate_unsigned
          Rt
          Rn
          imm12
          opc
          size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10111000100#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b01#2 : (BitVec 2)))) : Bool) : Bool), 643, (do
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
        (decode_ldrsw_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx
          Rt
          Rn
          imm9
          opc
          size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10111000100#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b11#2 : (BitVec 2)))) : Bool) : Bool), 644, (do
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
        (decode_ldrsw_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx
          Rt
          Rn
          imm9
          opc
          size)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 10) (Sail.BitVec.extractLsb __opcode 31 22)) == (0b1011100110#10 : (BitVec 10))) : Bool) : Bool), 645, (do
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
        let imm12 :=
          (BitVec.slice
            __opcode
            10
            12)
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
        (decode_ldrsw_imm_aarch64_instrs_memory_single_general_immediate_unsigned
          Rt
          Rn
          imm12
          opc
          size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 29 21)) == (0b111000000#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b01#2 : (BitVec 2))))) : Bool) : Bool), 646, (do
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
        (decode_str_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_post_idx
          Rt
          Rn
          imm9
          opc
          size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 29 21)) == (0b111000000#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b11#2 : (BitVec 2))))) : Bool) : Bool), 647, (do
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
        (decode_str_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_pre_idx
          Rt
          Rn
          imm9
          opc
          size)
        (pure false))⟩ ]

end
end IsaWitness.Std.Cycle.RegistryV2.Model
