/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Site
public import ArmFull.Fn.M1505

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.exception

def load3Sites (__opcode : BitVec 32) : List (Site Bool) := [
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x78#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b011100#6 : (BitVec 6))))) : Bool) : Bool), 548, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let opc := (BitVec.slice __opcode 12 3)
        let Rs := (BitVec.slice __opcode 16 5)
        let R := (BitVec.slice __opcode 22 1)
        let A := (BitVec.slice __opcode 23 1)
        let size := (BitVec.slice __opcode 30 2)
        (decode_lduminh_aarch64_instrs_memory_atomicops_ld Rt Rn opc Rs R A size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 20) (Sail.BitVec.extractLsb __opcode 29 10)) == (0x35061#20 : (BitVec 20)))) : Bool) : Bool), 549, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let size := (BitVec.slice __opcode 10 2)
        let S := (BitVec.slice __opcode 12 1)
        let opcode := (BitVec.slice __opcode 13 3)
        let R := (BitVec.slice __opcode 21 1)
        let L := (BitVec.slice __opcode 22 1)
        let Q := (BitVec.slice __opcode 30 1)
        (decode_ldap1_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb_ordered Rt Rn size S
          opcode R L Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 20) (Sail.BitVec.extractLsb __opcode 29 10)) == (0x34061#20 : (BitVec 20)))) : Bool) : Bool), 550, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let size := (BitVec.slice __opcode 10 2)
        let S := (BitVec.slice __opcode 12 1)
        let opcode := (BitVec.slice __opcode 13 3)
        let R := (BitVec.slice __opcode 21 1)
        let L := (BitVec.slice __opcode 22 1)
        let Q := (BitVec.slice __opcode 30 1)
        (decode_stl1_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb_ordered Rt Rn size
          S opcode R L Q)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 20) (Sail.BitVec.extractLsb __opcode 29 10)) == (0xE2FF0#20 : (BitVec 20)))) : Bool) : Bool), 551, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let Rs := (BitVec.slice __opcode 16 5)
        let size := (BitVec.slice __opcode 30 2)
        if (((((((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access __opcode 16)])) != 1#1) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                         __opcode 17)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                       __opcode 18)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                     __opcode 19)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                   __opcode 20)])) != 1#1)) : Bool)
        then sailThrow ((Error_ConstrainedUnpredictable ()))
        else
          (do
            (decode_ldapr_aarch64_instrs_memory_ordered_rcpc Rt Rn Rs size))
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 20) (Sail.BitVec.extractLsb __opcode 29 10)) == (0x67002#20 : (BitVec 20)))) : Bool) : Bool), 552, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let size := (BitVec.slice __opcode 30 2)
        (decode_ldapr_aarch64_instrs_memory_ordered_rcpc_writeback Rt Rn size)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b0011100010111111110000#22 : (BitVec 22))) : Bool) : Bool), 553, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let Rs := (BitVec.slice __opcode 16 5)
        let size := (BitVec.slice __opcode 30 2)
        if (((((((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access __opcode 16)])) != 1#1) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                         __opcode 17)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                       __opcode 18)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                     __opcode 19)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                   __opcode 20)])) != 1#1)) : Bool)
        then sailThrow ((Error_ConstrainedUnpredictable ()))
        else
          (do
            (decode_ldaprb_aarch64_instrs_memory_ordered_rcpc Rt Rn Rs size))
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b0111100010111111110000#22 : (BitVec 22))) : Bool) : Bool), 554, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let Rs := (BitVec.slice __opcode 16 5)
        let size := (BitVec.slice __opcode 30 2)
        if (((((((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access __opcode 16)])) != 1#1) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                         __opcode 17)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                       __opcode 18)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                     __opcode 19)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                   __opcode 20)])) != 1#1)) : Bool)
        then sailThrow ((Error_ConstrainedUnpredictable ()))
        else
          (do
            (decode_ldaprh_aarch64_instrs_memory_ordered_rcpc Rt Rn Rs size))
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 29 21)) == (0b011001010#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b00#2 : (BitVec 2))))) : Bool) : Bool), 555, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let imm9 := (BitVec.slice __opcode 12 9)
        let opc := (BitVec.slice __opcode 22 2)
        let size := (BitVec.slice __opcode 30 2)
        (decode_ldapur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl
          Rt Rn imm9 opc size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b00011001010#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b00#2 : (BitVec 2)))) : Bool) : Bool), 556, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let imm9 := (BitVec.slice __opcode 12 9)
        let opc := (BitVec.slice __opcode 22 2)
        let size := (BitVec.slice __opcode 30 2)
        (decode_ldapurb_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl
          Rt Rn imm9 opc size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01011001010#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b00#2 : (BitVec 2)))) : Bool) : Bool), 557, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let imm9 := (BitVec.slice __opcode 12 9)
        let opc := (BitVec.slice __opcode 22 2)
        let size := (BitVec.slice __opcode 30 2)
        (decode_ldapurh_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl
          Rt Rn imm9 opc size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b000110011#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b00#2 : (BitVec 2))))) : Bool) : Bool), 558, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let imm9 := (BitVec.slice __opcode 12 9)
        let opc := (BitVec.slice __opcode 22 2)
        let size := (BitVec.slice __opcode 30 2)
        (decode_ldapursb_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl
          Rt Rn imm9 opc size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b010110011#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b00#2 : (BitVec 2))))) : Bool) : Bool), 559, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let imm9 := (BitVec.slice __opcode 12 9)
        let opc := (BitVec.slice __opcode 22 2)
        let size := (BitVec.slice __opcode 30 2)
        (decode_ldapursh_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl
          Rt Rn imm9 opc size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10011001100#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b00#2 : (BitVec 2)))) : Bool) : Bool), 560, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let imm9 := (BitVec.slice __opcode 12 9)
        let opc := (BitVec.slice __opcode 22 2)
        let size := (BitVec.slice __opcode 30 2)
        (decode_ldapursw_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl
          Rt Rn imm9 opc size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 29 21)) == (0b011001000#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b00#2 : (BitVec 2))))) : Bool) : Bool), 561, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let imm9 := (BitVec.slice __opcode 12 9)
        let opc := (BitVec.slice __opcode 22 2)
        let size := (BitVec.slice __opcode 30 2)
        (decode_stlur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl
          Rt Rn imm9 opc size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b00011001000#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b00#2 : (BitVec 2)))) : Bool) : Bool), 562, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let imm9 :=
          (BitVec.slice __opcode 12 9)
        let opc :=
          (BitVec.slice __opcode 22 2)
        let size :=
          (BitVec.slice __opcode 30 2)
        (decode_stlurb_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl
          Rt Rn imm9 opc size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01011001000#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b00#2 : (BitVec 2)))) : Bool) : Bool), 563, (do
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
        (decode_stlurh_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl
          Rt Rn imm9 opc size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b011101#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 22 21)) == (0b10#2 : (BitVec 2))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b10#2 : (BitVec 2))))) : Bool) : Bool), 564, (do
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
        (decode_ldapur_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_ordered
          Rt Rn imm9 opc size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b011101#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 22 21)) == (0b00#2 : (BitVec 2))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b10#2 : (BitVec 2))))) : Bool) : Bool), 565, (do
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
        (decode_stlur_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_ordered
          Rt Rn imm9 opc size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 20) (Sail.BitVec.extractLsb __opcode 29 10)) == (0x237FF#20 : (BitVec 20)))) : Bool) : Bool), 566, (do
        let Rt :=
          (BitVec.slice
            __opcode 0 5)
        let Rn :=
          (BitVec.slice
            __opcode 5 5)
        let Rt2 :=
          (BitVec.slice
            __opcode 10 5)
        let o0 :=
          (BitVec.slice
            __opcode 15 1)
        let Rs :=
          (BitVec.slice
            __opcode 16 5)
        let L :=
          (BitVec.slice
            __opcode 22 1)
        let size :=
          (BitVec.slice
            __opcode 30 2)
        if ((((((((((((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                                   __opcode
                                   10)])) != 1#1) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                                   __opcode
                                   11)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                                 __opcode
                                 12)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                               __opcode
                               13)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                             __opcode
                             14)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                           __opcode
                           16)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                         __opcode
                         17)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                       __opcode
                       18)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                     __opcode
                     19)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                   __opcode 20)])) != 1#1)) : Bool)
        then
          sailThrow ((Error_ConstrainedUnpredictable
            ()))
        else
          (do
            (decode_ldar_aarch64_instrs_memory_ordered
              Rt Rn Rt2 o0 Rs
              L size))
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b0000100011011111111111#22 : (BitVec 22))) : Bool) : Bool), 567, (do
        let Rt :=
          (BitVec.slice
            __opcode 0 5)
        let Rn :=
          (BitVec.slice
            __opcode 5 5)
        let Rt2 :=
          (BitVec.slice
            __opcode 10 5)
        let o0 :=
          (BitVec.slice
            __opcode 15 1)
        let Rs :=
          (BitVec.slice
            __opcode 16 5)
        let L :=
          (BitVec.slice
            __opcode 22 1)
        let size :=
          (BitVec.slice
            __opcode 30 2)
        if ((((((((((((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                                   __opcode
                                   10)])) != 1#1) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                                   __opcode
                                   11)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                                 __opcode
                                 12)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                               __opcode
                               13)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                             __opcode
                             14)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                           __opcode
                           16)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                         __opcode
                         17)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                       __opcode
                       18)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                     __opcode
                     19)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                   __opcode
                   20)])) != 1#1)) : Bool)
        then
          sailThrow ((Error_ConstrainedUnpredictable
            ()))
        else
          (do
            (decode_ldarb_aarch64_instrs_memory_ordered
              Rt Rn Rt2 o0
              Rs L size))
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b0100100011011111111111#22 : (BitVec 22))) : Bool) : Bool), 568, (do
        let Rt :=
          (BitVec.slice
            __opcode 0
            5)
        let Rn :=
          (BitVec.slice
            __opcode 5
            5)
        let Rt2 :=
          (BitVec.slice
            __opcode
            10 5)
        let o0 :=
          (BitVec.slice
            __opcode
            15 1)
        let Rs :=
          (BitVec.slice
            __opcode
            16 5)
        let L :=
          (BitVec.slice
            __opcode
            22 1)
        let size :=
          (BitVec.slice
            __opcode
            30 2)
        if ((((((((((((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                                   __opcode
                                   10)])) != 1#1) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                                   __opcode
                                   11)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                                 __opcode
                                 12)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                               __opcode
                               13)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                             __opcode
                             14)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                           __opcode
                           16)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                         __opcode
                         17)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                       __opcode
                       18)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                     __opcode
                     19)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                   __opcode
                   20)])) != 1#1)) : Bool)
        then
          sailThrow ((Error_ConstrainedUnpredictable
            ()))
        else
          (do
            (decode_ldarh_aarch64_instrs_memory_ordered
              Rt Rn
              Rt2 o0
              Rs L
              size))
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 20) (Sail.BitVec.extractLsb __opcode 29 10)) == (0x237DF#20 : (BitVec 20)))) : Bool) : Bool), 569, (do
        let Rt :=
          (BitVec.slice
            __opcode
            0 5)
        let Rn :=
          (BitVec.slice
            __opcode
            5 5)
        let Rt2 :=
          (BitVec.slice
            __opcode
            10 5)
        let o0 :=
          (BitVec.slice
            __opcode
            15 1)
        let Rs :=
          (BitVec.slice
            __opcode
            16 5)
        let L :=
          (BitVec.slice
            __opcode
            22 1)
        let size :=
          (BitVec.slice
            __opcode
            30 2)
        if ((((((((((((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                                   __opcode
                                   10)])) != 1#1) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                                   __opcode
                                   11)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                                 __opcode
                                 12)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                               __opcode
                               13)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                             __opcode
                             14)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                           __opcode
                           16)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                         __opcode
                         17)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                       __opcode
                       18)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                     __opcode
                     19)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                   __opcode
                   20)])) != 1#1)) : Bool)
        then
          sailThrow ((Error_ConstrainedUnpredictable
            ()))
        else
          (do
            (decode_ldlar_aarch64_instrs_memory_ordered
              Rt
              Rn
              Rt2
              o0
              Rs L
              size))
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b0000100011011111011111#22 : (BitVec 22))) : Bool) : Bool), 570, (do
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
        let Rt2 :=
          (BitVec.slice
            __opcode
            10
            5)
        let o0 :=
          (BitVec.slice
            __opcode
            15
            1)
        let Rs :=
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
        if ((((((((((((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                                   __opcode
                                   10)])) != 1#1) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                                   __opcode
                                   11)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                                 __opcode
                                 12)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                               __opcode
                               13)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                             __opcode
                             14)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                           __opcode
                           16)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                         __opcode
                         17)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                       __opcode
                       18)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                     __opcode
                     19)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                   __opcode
                   20)])) != 1#1)) : Bool)
        then
          sailThrow ((Error_ConstrainedUnpredictable
            ()))
        else
          (do
            (decode_ldlarb_aarch64_instrs_memory_ordered
              Rt
              Rn
              Rt2
              o0
              Rs
              L
              size))
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b0100100011011111011111#22 : (BitVec 22))) : Bool) : Bool), 571, (do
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
        let Rt2 :=
          (BitVec.slice
            __opcode
            10
            5)
        let o0 :=
          (BitVec.slice
            __opcode
            15
            1)
        let Rs :=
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
        if ((((((((((((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                                   __opcode
                                   10)])) != 1#1) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                                   __opcode
                                   11)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                                 __opcode
                                 12)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                               __opcode
                               13)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                             __opcode
                             14)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                           __opcode
                           16)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                         __opcode
                         17)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                       __opcode
                       18)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                     __opcode
                     19)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                   __opcode
                   20)])) != 1#1)) : Bool)
        then
          sailThrow ((Error_ConstrainedUnpredictable
            ()))
        else
          (do
            (decode_ldlarh_aarch64_instrs_memory_ordered
              Rt
              Rn
              Rt2
              o0
              Rs
              L
              size))
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 20) (Sail.BitVec.extractLsb __opcode 29 10)) == (0x227DF#20 : (BitVec 20)))) : Bool) : Bool), 572, (do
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
        let Rt2 :=
          (BitVec.slice
            __opcode
            10
            5)
        let o0 :=
          (BitVec.slice
            __opcode
            15
            1)
        let Rs :=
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
        if ((((((((((((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                                   __opcode
                                   10)])) != 1#1) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                                   __opcode
                                   11)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                                 __opcode
                                 12)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                               __opcode
                               13)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                             __opcode
                             14)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                           __opcode
                           16)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                         __opcode
                         17)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                       __opcode
                       18)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                     __opcode
                     19)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                   __opcode
                   20)])) != 1#1)) : Bool)
        then
          sailThrow ((Error_ConstrainedUnpredictable
            ()))
        else
          (do
            (decode_stllr_aarch64_instrs_memory_ordered
              Rt
              Rn
              Rt2
              o0
              Rs
              L
              size))
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b0000100010011111011111#22 : (BitVec 22))) : Bool) : Bool), 573, (do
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
        let Rt2 :=
          (BitVec.slice
            __opcode
            10
            5)
        let o0 :=
          (BitVec.slice
            __opcode
            15
            1)
        let Rs :=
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
        if ((((((((((((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                                   __opcode
                                   10)])) != 1#1) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                                   __opcode
                                   11)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                                 __opcode
                                 12)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                               __opcode
                               13)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                             __opcode
                             14)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                           __opcode
                           16)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                         __opcode
                         17)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                       __opcode
                       18)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                     __opcode
                     19)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                   __opcode
                   20)])) != 1#1)) : Bool)
        then
          sailThrow ((Error_ConstrainedUnpredictable
            ()))
        else
          (do
            (decode_stllrb_aarch64_instrs_memory_ordered
              Rt
              Rn
              Rt2
              o0
              Rs
              L
              size))
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b0100100010011111011111#22 : (BitVec 22))) : Bool) : Bool), 574, (do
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
        let Rt2 :=
          (BitVec.slice
            __opcode
            10
            5)
        let o0 :=
          (BitVec.slice
            __opcode
            15
            1)
        let Rs :=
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
        if ((((((((((((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                                   __opcode
                                   10)])) != 1#1) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                                   __opcode
                                   11)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                                 __opcode
                                 12)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                               __opcode
                               13)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                             __opcode
                             14)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                           __opcode
                           16)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                         __opcode
                         17)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                       __opcode
                       18)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                     __opcode
                     19)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                   __opcode
                   20)])) != 1#1)) : Bool)
        then
          sailThrow ((Error_ConstrainedUnpredictable
            ()))
        else
          (do
            (decode_stllrh_aarch64_instrs_memory_ordered
              Rt
              Rn
              Rt2
              o0
              Rs
              L
              size))
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 20) (Sail.BitVec.extractLsb __opcode 29 10)) == (0x227FF#20 : (BitVec 20)))) : Bool) : Bool), 575, (do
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
        let Rt2 :=
          (BitVec.slice
            __opcode
            10
            5)
        let o0 :=
          (BitVec.slice
            __opcode
            15
            1)
        let Rs :=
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
        if ((((((((((((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                                   __opcode
                                   10)])) != 1#1) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                                   __opcode
                                   11)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                                 __opcode
                                 12)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                               __opcode
                               13)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                             __opcode
                             14)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                           __opcode
                           16)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                         __opcode
                         17)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                       __opcode
                       18)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                     __opcode
                     19)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                   __opcode
                   20)])) != 1#1)) : Bool)
        then
          sailThrow ((Error_ConstrainedUnpredictable
            ()))
        else
          (do
            (decode_stlr_aarch64_instrs_memory_ordered
              Rt
              Rn
              Rt2
              o0
              Rs
              L
              size))
        (pure false))⟩ ]

end
end IsaWitness.Std.Cycle.RegistryV2.Model
