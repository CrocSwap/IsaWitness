/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Site
public import ArmFull.Fn.M1510

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.exception

def load8Sites (__opcode : BitVec 32) : List (Site Unit) := [
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11011001111#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b01#2 : (BitVec 2)))) : Bool) : Bool), 983, (do
        let Xt := (BitVec.slice __opcode 0 5)
        let Xn := (BitVec.slice __opcode 5 5)
        let imm9 := (BitVec.slice __opcode 12 9)
        (decode_stz2g_aarch64_instrs_integer_tags_mcsettagpairandzerodatapost Xt Xn imm9))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11011001111#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b11#2 : (BitVec 2)))) : Bool) : Bool), 984, (do
        let Xt := (BitVec.slice __opcode 0 5)
        let Xn := (BitVec.slice __opcode 5 5)
        let imm9 := (BitVec.slice __opcode 12 9)
        (decode_stz2g_aarch64_instrs_integer_tags_mcsettagpairandzerodatapre Xt Xn imm9))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11011001111#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b10#2 : (BitVec 2)))) : Bool) : Bool), 985, (do
        let Xt := (BitVec.slice __opcode 0 5)
        let Xn := (BitVec.slice __opcode 5 5)
        let imm9 := (BitVec.slice __opcode 12 9)
        (decode_stz2g_aarch64_instrs_integer_tags_mcsettagpairandzerodata Xt Xn imm9))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11011001011#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b01#2 : (BitVec 2)))) : Bool) : Bool), 986, (do
        let Xt := (BitVec.slice __opcode 0 5)
        let Xn := (BitVec.slice __opcode 5 5)
        let imm9 := (BitVec.slice __opcode 12 9)
        (decode_stzg_aarch64_instrs_integer_tags_mcsettagandzerodatapost Xt Xn imm9))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11011001011#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b11#2 : (BitVec 2)))) : Bool) : Bool), 987, (do
        let Xt := (BitVec.slice __opcode 0 5)
        let Xn := (BitVec.slice __opcode 5 5)
        let imm9 := (BitVec.slice __opcode 12 9)
        (decode_stzg_aarch64_instrs_integer_tags_mcsettagandzerodatapre Xt Xn imm9))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11011001011#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b10#2 : (BitVec 2)))) : Bool) : Bool), 988, (do
        let Xt := (BitVec.slice __opcode 0 5)
        let Xn := (BitVec.slice __opcode 5 5)
        let imm9 := (BitVec.slice __opcode 12 9)
        (decode_stzg_aarch64_instrs_integer_tags_mcsettagandzerodata Xt Xn imm9))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b1101100100100000000000#22 : (BitVec 22))) : Bool) : Bool), 989, (do
        let Xt := (BitVec.slice __opcode 0 5)
        let Xn := (BitVec.slice __opcode 5 5)
        (decode_stzgm_aarch64_instrs_integer_tags_mcsettagandzeroarray Xt Xn))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b111000#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b100000#6 : (BitVec 6)))))) : Bool) : Bool), 1000, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let Rs := (BitVec.slice __opcode 16 5)
        let R := (BitVec.slice __opcode 22 1)
        let A := (BitVec.slice __opcode 23 1)
        let size := (BitVec.slice __opcode 30 2)
        (decode_swp_aarch64_instrs_memory_atomicops_swp Rt Rn Rs R A size))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x38#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b100000#6 : (BitVec 6))))) : Bool) : Bool), 1001, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let Rs := (BitVec.slice __opcode 16 5)
        let R := (BitVec.slice __opcode 22 1)
        let A := (BitVec.slice __opcode 23 1)
        let size := (BitVec.slice __opcode 30 2)
        (decode_swpb_aarch64_instrs_memory_atomicops_swp Rt Rn Rs R A
          size))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x78#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b100000#6 : (BitVec 6))))) : Bool) : Bool), 1002, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let Rs := (BitVec.slice __opcode 16 5)
        let R := (BitVec.slice __opcode 22 1)
        let A := (BitVec.slice __opcode 23 1)
        let size := (BitVec.slice __opcode 30 2)
        (decode_swph_aarch64_instrs_memory_atomicops_swp Rt Rn Rs
          R A size))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x19#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b100000#6 : (BitVec 6))))) : Bool) : Bool), 1003, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let opc := (BitVec.slice __opcode 12 3)
        let o3 := (BitVec.slice __opcode 15 1)
        let Rt2 := (BitVec.slice __opcode 16 5)
        let R := (BitVec.slice __opcode 22 1)
        let A := (BitVec.slice __opcode 23 1)
        let S := (BitVec.slice __opcode 30 1)
        (decode_swpp_aarch64_instrs_memory_atomicops_swp_128
          Rt Rn opc o3 Rt2 R A S))⟩ ]

end
end IsaWitness.Std.Cycle.RegistryV2.Model
