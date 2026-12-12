/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Site
public import ArmFull.Fn.M1509

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.exception

def load7Sites (__opcode : BitVec 32) : List (Site Bool) := [
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b00111000000#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b00#2 : (BitVec 2)))) : Bool) : Bool), 688, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let imm9 := (BitVec.slice __opcode 12 9)
        let opc := (BitVec.slice __opcode 22 2)
        let size := (BitVec.slice __opcode 30 2)
        (decode_sturb_aarch64_instrs_memory_single_general_immediate_signed_offset_normal Rt Rn imm9
          opc size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01111000000#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b00#2 : (BitVec 2)))) : Bool) : Bool), 689, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let imm9 := (BitVec.slice __opcode 12 9)
        let opc := (BitVec.slice __opcode 22 2)
        let size := (BitVec.slice __opcode 30 2)
        (decode_sturh_aarch64_instrs_memory_single_general_immediate_signed_offset_normal Rt Rn
          imm9 opc size)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 10) (Sail.BitVec.extractLsb __opcode 31 22)) == (0b1111100110#10 : (BitVec 10))) : Bool) : Bool), 716, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let imm12 := (BitVec.slice __opcode 10 12)
        let opc := (BitVec.slice __opcode 22 2)
        let size := (BitVec.slice __opcode 30 2)
        (decode_prfm_imm_aarch64_instrs_memory_single_general_immediate_unsigned Rt Rn imm12
          opc size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x19#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000010#6 : (BitVec 6))))) : Bool) : Bool), 720, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let Rs := (BitVec.slice __opcode 16 5)
        let R := (BitVec.slice __opcode 22 1)
        let A := (BitVec.slice __opcode 23 1)
        let S := (BitVec.slice __opcode 30 1)
        (decode_rcwcas_aarch64_instrs_memory_rcw_cas Rt Rn Rs R A S)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x19#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000011#6 : (BitVec 6))))) : Bool) : Bool), 721, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let Rs := (BitVec.slice __opcode 16 5)
        let R := (BitVec.slice __opcode 22 1)
        let A := (BitVec.slice __opcode 23 1)
        let S := (BitVec.slice __opcode 30 1)
        (decode_rcwcasp_aarch64_instrs_memory_rcw_cas_128 Rt Rn Rs R A S)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x38#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b100100#6 : (BitVec 6))))) : Bool) : Bool), 722, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let opc := (BitVec.slice __opcode 12 3)
        let o3 := (BitVec.slice __opcode 15 1)
        let Rs := (BitVec.slice __opcode 16 5)
        let R := (BitVec.slice __opcode 22 1)
        let A := (BitVec.slice __opcode 23 1)
        let S := (BitVec.slice __opcode 30 1)
        (decode_rcwclr_aarch64_instrs_memory_rcw_ld_rcwclr Rt Rn opc o3 Rs R A S)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x19#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b100100#6 : (BitVec 6))))) : Bool) : Bool), 723, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let opc := (BitVec.slice __opcode 12 3)
        let o3 := (BitVec.slice __opcode 15 1)
        let Rt2 := (BitVec.slice __opcode 16 5)
        let R := (BitVec.slice __opcode 22 1)
        let A := (BitVec.slice __opcode 23 1)
        let S := (BitVec.slice __opcode 30 1)
        (decode_rcwclrp_aarch64_instrs_memory_rcw_ld_128_rcwclrp Rt Rn opc o3
          Rt2 R A S)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x59#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000010#6 : (BitVec 6))))) : Bool) : Bool), 724, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let Rs := (BitVec.slice __opcode 16 5)
        let R := (BitVec.slice __opcode 22 1)
        let A := (BitVec.slice __opcode 23 1)
        let S := (BitVec.slice __opcode 30 1)
        (decode_rcwscas_aarch64_instrs_memory_rcws_cas Rt Rn Rs R A S)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x59#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000011#6 : (BitVec 6))))) : Bool) : Bool), 725, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let Rs := (BitVec.slice __opcode 16 5)
        let R := (BitVec.slice __opcode 22 1)
        let A := (BitVec.slice __opcode 23 1)
        let S := (BitVec.slice __opcode 30 1)
        (decode_rcwscasp_aarch64_instrs_memory_rcws_cas_128 Rt Rn Rs R
          A S)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x78#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b100100#6 : (BitVec 6))))) : Bool) : Bool), 726, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let opc := (BitVec.slice __opcode 12 3)
        let o3 := (BitVec.slice __opcode 15 1)
        let Rs := (BitVec.slice __opcode 16 5)
        let R := (BitVec.slice __opcode 22 1)
        let A := (BitVec.slice __opcode 23 1)
        let S := (BitVec.slice __opcode 30 1)
        (decode_rcwsclr_aarch64_instrs_memory_rcws_ld_rcwsclr Rt
          Rn opc o3 Rs R A S)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x59#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b100100#6 : (BitVec 6))))) : Bool) : Bool), 727, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let opc := (BitVec.slice __opcode 12 3)
        let o3 := (BitVec.slice __opcode 15 1)
        let Rt2 := (BitVec.slice __opcode 16 5)
        let R := (BitVec.slice __opcode 22 1)
        let A := (BitVec.slice __opcode 23 1)
        let S := (BitVec.slice __opcode 30 1)
        (decode_rcwsclrp_aarch64_instrs_memory_rcws_ld_128_rcwsclrp
          Rt Rn opc o3 Rt2 R A S)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x38#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b101100#6 : (BitVec 6))))) : Bool) : Bool), 728, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let opc := (BitVec.slice __opcode 12 3)
        let o3 := (BitVec.slice __opcode 15 1)
        let Rs := (BitVec.slice __opcode 16 5)
        let R := (BitVec.slice __opcode 22 1)
        let A := (BitVec.slice __opcode 23 1)
        let S := (BitVec.slice __opcode 30 1)
        (decode_rcwset_aarch64_instrs_memory_rcw_ld_rcwset
          Rt Rn opc o3 Rs R A S)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x19#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b101100#6 : (BitVec 6))))) : Bool) : Bool), 729, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let opc := (BitVec.slice __opcode 12 3)
        let o3 := (BitVec.slice __opcode 15 1)
        let Rt2 := (BitVec.slice __opcode 16 5)
        let R := (BitVec.slice __opcode 22 1)
        let A := (BitVec.slice __opcode 23 1)
        let S := (BitVec.slice __opcode 30 1)
        (decode_rcwsetp_aarch64_instrs_memory_rcw_ld_128_rcwsetp
          Rt Rn opc o3 Rt2 R A S)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x78#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b101100#6 : (BitVec 6))))) : Bool) : Bool), 730, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let opc := (BitVec.slice __opcode 12 3)
        let o3 := (BitVec.slice __opcode 15 1)
        let Rs := (BitVec.slice __opcode 16 5)
        let R := (BitVec.slice __opcode 22 1)
        let A := (BitVec.slice __opcode 23 1)
        let S := (BitVec.slice __opcode 30 1)
        (decode_rcwsset_aarch64_instrs_memory_rcws_ld_rcwsset
          Rt Rn opc o3 Rs R A S)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x59#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b101100#6 : (BitVec 6))))) : Bool) : Bool), 731, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let opc :=
          (BitVec.slice __opcode 12 3)
        let o3 := (BitVec.slice __opcode 15 1)
        let Rt2 :=
          (BitVec.slice __opcode 16 5)
        let R := (BitVec.slice __opcode 22 1)
        let A := (BitVec.slice __opcode 23 1)
        let S := (BitVec.slice __opcode 30 1)
        (decode_rcwssetp_aarch64_instrs_memory_rcws_ld_128_rcwssetp
          Rt Rn opc o3 Rt2 R A S)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x78#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b101000#6 : (BitVec 6))))) : Bool) : Bool), 732, (do
        let Rt :=
          (BitVec.slice __opcode 0 5)
        let Rn :=
          (BitVec.slice __opcode 5 5)
        let opc :=
          (BitVec.slice __opcode 12 3)
        let o3 :=
          (BitVec.slice __opcode 15 1)
        let Rs :=
          (BitVec.slice __opcode 16 5)
        let R :=
          (BitVec.slice __opcode 22 1)
        let A :=
          (BitVec.slice __opcode 23 1)
        let S :=
          (BitVec.slice __opcode 30 1)
        (decode_rcwsswp_aarch64_instrs_memory_rcws_swp
          Rt Rn opc o3 Rs R A S)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x59#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b101000#6 : (BitVec 6))))) : Bool) : Bool), 733, (do
        let Rt :=
          (BitVec.slice __opcode 0 5)
        let Rn :=
          (BitVec.slice __opcode 5 5)
        let opc :=
          (BitVec.slice __opcode 12 3)
        let o3 :=
          (BitVec.slice __opcode 15 1)
        let Rt2 :=
          (BitVec.slice __opcode 16 5)
        let R :=
          (BitVec.slice __opcode 22 1)
        let A :=
          (BitVec.slice __opcode 23 1)
        let S :=
          (BitVec.slice __opcode 30 1)
        (decode_rcwsswpp_aarch64_instrs_memory_rcws_swp_128
          Rt Rn opc o3 Rt2 R A S)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x38#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b101000#6 : (BitVec 6))))) : Bool) : Bool), 734, (do
        let Rt :=
          (BitVec.slice __opcode 0
            5)
        let Rn :=
          (BitVec.slice __opcode 5
            5)
        let opc :=
          (BitVec.slice __opcode
            12 3)
        let o3 :=
          (BitVec.slice __opcode
            15 1)
        let Rs :=
          (BitVec.slice __opcode
            16 5)
        let R :=
          (BitVec.slice __opcode
            22 1)
        let A :=
          (BitVec.slice __opcode
            23 1)
        let S :=
          (BitVec.slice __opcode
            30 1)
        (decode_rcwswp_aarch64_instrs_memory_rcw_swp
          Rt Rn opc o3 Rs R A S)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x19#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b101000#6 : (BitVec 6))))) : Bool) : Bool), 735, (do
        let Rt :=
          (BitVec.slice
            __opcode 0 5)
        let Rn :=
          (BitVec.slice
            __opcode 5 5)
        let opc :=
          (BitVec.slice
            __opcode 12 3)
        let o3 :=
          (BitVec.slice
            __opcode 15 1)
        let Rt2 :=
          (BitVec.slice
            __opcode 16 5)
        let R :=
          (BitVec.slice
            __opcode 22 1)
        let A :=
          (BitVec.slice
            __opcode 23 1)
        let S :=
          (BitVec.slice
            __opcode 30 1)
        (decode_rcwswpp_aarch64_instrs_memory_rcw_swp_128
          Rt Rn opc o3 Rt2 R A
          S)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11111000101#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 14 14)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b10#2 : (BitVec 2))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 4 3)) == (0b11#2 : (BitVec 2)))))) : Bool) : Bool), 743, (do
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
        (decode_rprfm_reg_aarch64_instrs_memory_single_general_range
          Rt Rn S
          option_name Rm
          opc size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 29 21)) == (0b011001110#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 13 10)) == (0x1#4 : (BitVec 4)))) : Bool) : Bool), 787, (do
        let Rd :=
          (BitVec.slice
            __opcode 0
            5)
        let Rn :=
          (BitVec.slice
            __opcode 5
            5)
        let op2 :=
          (BitVec.slice
            __opcode
            12 4)
        let Rs :=
          (BitVec.slice
            __opcode
            16 5)
        let sz :=
          (BitVec.slice
            __opcode
            30 2)
        (decode_setp_aarch64_instrs_memory_mcpymset_set
          Rd Rn op2 Rs
          sz)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 29 21)) == (0b011001110#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 13 10)) == (0x9#4 : (BitVec 4)))) : Bool) : Bool), 788, (do
        let Rd :=
          (BitVec.slice
            __opcode
            0 5)
        let Rn :=
          (BitVec.slice
            __opcode
            5 5)
        let op2 :=
          (BitVec.slice
            __opcode
            12 4)
        let Rs :=
          (BitVec.slice
            __opcode
            16 5)
        let sz :=
          (BitVec.slice
            __opcode
            30 2)
        (decode_setpn_aarch64_instrs_memory_mcpymset_set
          Rd Rn
          op2 Rs
          sz)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 29 21)) == (0b011001110#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 13 10)) == (0x5#4 : (BitVec 4)))) : Bool) : Bool), 789, (do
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
        let op2 :=
          (BitVec.slice
            __opcode
            12
            4)
        let Rs :=
          (BitVec.slice
            __opcode
            16
            5)
        let sz :=
          (BitVec.slice
            __opcode
            30
            2)
        (decode_setpt_aarch64_instrs_memory_mcpymset_set
          Rd
          Rn
          op2
          Rs
          sz)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 29 21)) == (0b011001110#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 13 10)) == (0xD#4 : (BitVec 4)))) : Bool) : Bool), 790, (do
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
        let op2 :=
          (BitVec.slice
            __opcode
            12
            4)
        let Rs :=
          (BitVec.slice
            __opcode
            16
            5)
        let sz :=
          (BitVec.slice
            __opcode
            30
            2)
        (decode_setptn_aarch64_instrs_memory_mcpymset_set
          Rd
          Rn
          op2
          Rs
          sz)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 29 21)) == (0b011101110#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 13 10)) == (0x1#4 : (BitVec 4)))) : Bool) : Bool), 792, (do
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
        let op2 :=
          (BitVec.slice
            __opcode
            12
            4)
        let Rs :=
          (BitVec.slice
            __opcode
            16
            5)
        let sz :=
          (BitVec.slice
            __opcode
            30
            2)
        (decode_setgp_aarch64_instrs_memory_mcpymset_setg
          Rd
          Rn
          op2
          Rs
          sz)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 29 21)) == (0b011101110#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 13 10)) == (0x9#4 : (BitVec 4)))) : Bool) : Bool), 793, (do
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
        let op2 :=
          (BitVec.slice
            __opcode
            12
            4)
        let Rs :=
          (BitVec.slice
            __opcode
            16
            5)
        let sz :=
          (BitVec.slice
            __opcode
            30
            2)
        (decode_setgpn_aarch64_instrs_memory_mcpymset_setg
          Rd
          Rn
          op2
          Rs
          sz)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 29 21)) == (0b011101110#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 13 10)) == (0x5#4 : (BitVec 4)))) : Bool) : Bool), 794, (do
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
        let op2 :=
          (BitVec.slice
            __opcode
            12
            4)
        let Rs :=
          (BitVec.slice
            __opcode
            16
            5)
        let sz :=
          (BitVec.slice
            __opcode
            30
            2)
        (decode_setgpt_aarch64_instrs_memory_mcpymset_setg
          Rd
          Rn
          op2
          Rs
          sz)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 29 21)) == (0b011101110#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 13 10)) == (0xD#4 : (BitVec 4)))) : Bool) : Bool), 795, (do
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
        let op2 :=
          (BitVec.slice
            __opcode
            12
            4)
        let Rs :=
          (BitVec.slice
            __opcode
            16
            5)
        let sz :=
          (BitVec.slice
            __opcode
            30
            2)
        (decode_setgptn_aarch64_instrs_memory_mcpymset_setg
          Rd
          Rn
          op2
          Rs
          sz)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11011001101#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b01#2 : (BitVec 2)))) : Bool) : Bool), 969, (do
        let Xt :=
          (BitVec.slice
            __opcode
            0
            5)
        let Xn :=
          (BitVec.slice
            __opcode
            5
            5)
        let imm9 :=
          (BitVec.slice
            __opcode
            12
            9)
        (decode_st2g_aarch64_instrs_integer_tags_mcsettagpairpost
          Xt
          Xn
          imm9)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11011001101#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b11#2 : (BitVec 2)))) : Bool) : Bool), 970, (do
        let Xt :=
          (BitVec.slice
            __opcode
            0
            5)
        let Xn :=
          (BitVec.slice
            __opcode
            5
            5)
        let imm9 :=
          (BitVec.slice
            __opcode
            12
            9)
        (decode_st2g_aarch64_instrs_integer_tags_mcsettagpairpre
          Xt
          Xn
          imm9)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11011001101#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b10#2 : (BitVec 2)))) : Bool) : Bool), 971, (do
        let Xt :=
          (BitVec.slice
            __opcode
            0
            5)
        let Xn :=
          (BitVec.slice
            __opcode
            5
            5)
        let imm9 :=
          (BitVec.slice
            __opcode
            12
            9)
        (decode_st2g_aarch64_instrs_integer_tags_mcsettagpair
          Xt
          Xn
          imm9)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b1111100000111111100100#22 : (BitVec 22))) : Bool) : Bool), 972, (do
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
        (decode_st64b_aarch64_instrs_memory_atomicops_st_acc_st64b
          Rt
          Rn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11111000001#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b101100#6 : (BitVec 6)))) : Bool) : Bool), 973, (do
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
        let Rs :=
          (BitVec.slice
            __opcode
            16
            5)
        (decode_st64bv_aarch64_instrs_memory_atomicops_st_acc_st64bv
          Rt
          Rn
          Rs)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11111000001#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b101000#6 : (BitVec 6)))) : Bool) : Bool), 974, (do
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
        let Rs :=
          (BitVec.slice
            __opcode
            16
            5)
        (decode_st64bv0_aarch64_instrs_memory_atomicops_st_acc_st64bv0
          Rt
          Rn
          Rs)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11011001001#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b01#2 : (BitVec 2)))) : Bool) : Bool), 975, (do
        let Xt :=
          (BitVec.slice
            __opcode
            0
            5)
        let Xn :=
          (BitVec.slice
            __opcode
            5
            5)
        let imm9 :=
          (BitVec.slice
            __opcode
            12
            9)
        (decode_stg_aarch64_instrs_integer_tags_mcsettagpost
          Xt
          Xn
          imm9)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11011001001#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b11#2 : (BitVec 2)))) : Bool) : Bool), 976, (do
        let Xt :=
          (BitVec.slice
            __opcode
            0
            5)
        let Xn :=
          (BitVec.slice
            __opcode
            5
            5)
        let imm9 :=
          (BitVec.slice
            __opcode
            12
            9)
        (decode_stg_aarch64_instrs_integer_tags_mcsettagpre
          Xt
          Xn
          imm9)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11011001001#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b10#2 : (BitVec 2)))) : Bool) : Bool), 977, (do
        let Xt :=
          (BitVec.slice
            __opcode
            0
            5)
        let Xn :=
          (BitVec.slice
            __opcode
            5
            5)
        let imm9 :=
          (BitVec.slice
            __opcode
            12
            9)
        (decode_stg_aarch64_instrs_integer_tags_mcsettag
          Xt
          Xn
          imm9)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b1101100110100000000000#22 : (BitVec 22))) : Bool) : Bool), 978, (do
        let Xt :=
          (BitVec.slice
            __opcode
            0
            5)
        let Xn :=
          (BitVec.slice
            __opcode
            5
            5)
        (decode_stgm_aarch64_instrs_integer_tags_mcsettagarray
          Xt
          Xn)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 10) (Sail.BitVec.extractLsb __opcode 31 22)) == (0b0110100010#10 : (BitVec 10))) : Bool) : Bool), 979, (do
        let Xt :=
          (BitVec.slice
            __opcode
            0
            5)
        let Xn :=
          (BitVec.slice
            __opcode
            5
            5)
        let Xt2 :=
          (BitVec.slice
            __opcode
            10
            5)
        let simm7 :=
          (BitVec.slice
            __opcode
            15
            7)
        (decode_stgp_aarch64_instrs_integer_tags_mcsettaganddatapairpost
          Xt
          Xn
          Xt2
          simm7)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 10) (Sail.BitVec.extractLsb __opcode 31 22)) == (0b0110100110#10 : (BitVec 10))) : Bool) : Bool), 980, (do
        let Xt :=
          (BitVec.slice
            __opcode
            0
            5)
        let Xn :=
          (BitVec.slice
            __opcode
            5
            5)
        let Xt2 :=
          (BitVec.slice
            __opcode
            10
            5)
        let simm7 :=
          (BitVec.slice
            __opcode
            15
            7)
        (decode_stgp_aarch64_instrs_integer_tags_mcsettaganddatapairpre
          Xt
          Xn
          Xt2
          simm7)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 10) (Sail.BitVec.extractLsb __opcode 31 22)) == (0b0110100100#10 : (BitVec 10))) : Bool) : Bool), 981, (do
        let Xt :=
          (BitVec.slice
            __opcode
            0
            5)
        let Xn :=
          (BitVec.slice
            __opcode
            5
            5)
        let Xt2 :=
          (BitVec.slice
            __opcode
            10
            5)
        let simm7 :=
          (BitVec.slice
            __opcode
            15
            7)
        (decode_stgp_aarch64_instrs_integer_tags_mcsettaganddatapair
          Xt
          Xn
          Xt2
          simm7)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 29 21)) == (0b011001000#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b000#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b10#2 : (BitVec 2)))))) : Bool) : Bool), 982, (do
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
        let opc2 :=
          (BitVec.slice
            __opcode
            12
            4)
        let Rt2 :=
          (BitVec.slice
            __opcode
            16
            5)
        let L :=
          (BitVec.slice
            __opcode
            22
            1)
        let size :=
          (BitVec.slice
            __opcode
            30
            2)
        (decode_stilp_aarch64_instrs_memory_ordered_pair_stilp
          Rt
          Rn
          opc2
          Rt2
          L
          size)
        (pure false))⟩ ]

end
end IsaWitness.Std.Cycle.RegistryV2.Model
