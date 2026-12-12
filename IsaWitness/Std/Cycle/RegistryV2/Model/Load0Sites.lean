/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Site
public import ArmFull.Fn.M1502

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.exception

def load0Sites (__opcode : BitVec 32) : List (Site Bool) := [
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 29 23)) == (0b0010001#7 : (BitVec 7))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 5) (Sail.BitVec.extractLsb __opcode 14 10)) == (0b11111#5 : (BitVec 5)))))) : Bool) : Bool), 113, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let o0 := (BitVec.slice __opcode 15 1)
        let Rs := (BitVec.slice __opcode 16 5)
        let L := (BitVec.slice __opcode 22 1)
        let size := (BitVec.slice __opcode 30 2)
        (decode_cas_aarch64_instrs_memory_atomicops_cas_single Rt Rn o0 Rs L size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b000010001#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 5) (Sail.BitVec.extractLsb __opcode 14 10)) == (0b11111#5 : (BitVec 5))))) : Bool) : Bool), 114, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let o0 := (BitVec.slice __opcode 15 1)
        let Rs := (BitVec.slice __opcode 16 5)
        let L := (BitVec.slice __opcode 22 1)
        let size := (BitVec.slice __opcode 30 2)
        (decode_casb_aarch64_instrs_memory_atomicops_cas_single Rt Rn o0 Rs L size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b010010001#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 5) (Sail.BitVec.extractLsb __opcode 14 10)) == (0b11111#5 : (BitVec 5))))) : Bool) : Bool), 115, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let o0 := (BitVec.slice __opcode 15 1)
        let Rs := (BitVec.slice __opcode 16 5)
        let L := (BitVec.slice __opcode 22 1)
        let size := (BitVec.slice __opcode 30 2)
        (decode_cash_aarch64_instrs_memory_atomicops_cas_single Rt Rn o0 Rs L size)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 29 23)) == (0b0010000#7 : (BitVec 7))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 5) (Sail.BitVec.extractLsb __opcode 14 10)) == (0b11111#5 : (BitVec 5)))))) : Bool) : Bool), 116, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let Rt2 := (BitVec.slice __opcode 10 5)
        let o0 := (BitVec.slice __opcode 15 1)
        let Rs := (BitVec.slice __opcode 16 5)
        let L := (BitVec.slice __opcode 22 1)
        let sz := (BitVec.slice __opcode 30 1)
        (decode_casp_aarch64_instrs_memory_atomicops_cas_pair Rt Rn Rt2 o0 Rs L sz)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b011101#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000001#6 : (BitVec 6))))) : Bool) : Bool), 153, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let op2 := (BitVec.slice __opcode 12 4)
        let Rs := (BitVec.slice __opcode 16 5)
        let op1 := (BitVec.slice __opcode 22 2)
        let sz := (BitVec.slice __opcode 30 2)
        (decode_cpyp_aarch64_instrs_memory_mcpymset_cpy Rd Rn op2 Rs op1 sz)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b011101#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b110001#6 : (BitVec 6))))) : Bool) : Bool), 154, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let op2 := (BitVec.slice __opcode 12 4)
        let Rs := (BitVec.slice __opcode 16 5)
        let op1 := (BitVec.slice __opcode 22 2)
        let sz := (BitVec.slice __opcode 30 2)
        (decode_cpypn_aarch64_instrs_memory_mcpymset_cpy Rd Rn op2 Rs op1 sz)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b011101#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b100001#6 : (BitVec 6))))) : Bool) : Bool), 155, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let op2 := (BitVec.slice __opcode 12 4)
        let Rs := (BitVec.slice __opcode 16 5)
        let op1 := (BitVec.slice __opcode 22 2)
        let sz := (BitVec.slice __opcode 30 2)
        (decode_cpyprn_aarch64_instrs_memory_mcpymset_cpy Rd Rn op2 Rs op1 sz)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b011101#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001001#6 : (BitVec 6))))) : Bool) : Bool), 156, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let op2 := (BitVec.slice __opcode 12 4)
        let Rs := (BitVec.slice __opcode 16 5)
        let op1 := (BitVec.slice __opcode 22 2)
        let sz := (BitVec.slice __opcode 30 2)
        (decode_cpyprt_aarch64_instrs_memory_mcpymset_cpy Rd Rn op2 Rs op1
          sz)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b011101#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111001#6 : (BitVec 6))))) : Bool) : Bool), 157, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let op2 := (BitVec.slice __opcode 12 4)
        let Rs := (BitVec.slice __opcode 16 5)
        let op1 := (BitVec.slice __opcode 22 2)
        let sz := (BitVec.slice __opcode 30 2)
        (decode_cpyprtn_aarch64_instrs_memory_mcpymset_cpy Rd Rn op2
          Rs op1 sz)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b011101#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b101001#6 : (BitVec 6))))) : Bool) : Bool), 158, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let op2 := (BitVec.slice __opcode 12 4)
        let Rs := (BitVec.slice __opcode 16 5)
        let op1 := (BitVec.slice __opcode 22 2)
        let sz := (BitVec.slice __opcode 30 2)
        (decode_cpyprtrn_aarch64_instrs_memory_mcpymset_cpy Rd Rn
          op2 Rs op1 sz)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b011101#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b011001#6 : (BitVec 6))))) : Bool) : Bool), 159, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let op2 := (BitVec.slice __opcode 12 4)
        let Rs := (BitVec.slice __opcode 16 5)
        let op1 := (BitVec.slice __opcode 22 2)
        let sz := (BitVec.slice __opcode 30 2)
        (decode_cpyprtwn_aarch64_instrs_memory_mcpymset_cpy Rd
          Rn op2 Rs op1 sz)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b011101#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001101#6 : (BitVec 6))))) : Bool) : Bool), 160, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let op2 := (BitVec.slice __opcode 12 4)
        let Rs := (BitVec.slice __opcode 16 5)
        let op1 := (BitVec.slice __opcode 22 2)
        let sz := (BitVec.slice __opcode 30 2)
        (decode_cpypt_aarch64_instrs_memory_mcpymset_cpy
          Rd Rn op2 Rs op1 sz)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b011101#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111101#6 : (BitVec 6))))) : Bool) : Bool), 161, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let op2 := (BitVec.slice __opcode 12 4)
        let Rs := (BitVec.slice __opcode 16 5)
        let op1 := (BitVec.slice __opcode 22 2)
        let sz := (BitVec.slice __opcode 30 2)
        (decode_cpyptn_aarch64_instrs_memory_mcpymset_cpy
          Rd Rn op2 Rs op1 sz)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b011101#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b101101#6 : (BitVec 6))))) : Bool) : Bool), 162, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let op2 := (BitVec.slice __opcode 12 4)
        let Rs := (BitVec.slice __opcode 16 5)
        let op1 := (BitVec.slice __opcode 22 2)
        let sz := (BitVec.slice __opcode 30 2)
        (decode_cpyptrn_aarch64_instrs_memory_mcpymset_cpy
          Rd Rn op2 Rs op1 sz)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b011101#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b011101#6 : (BitVec 6))))) : Bool) : Bool), 163, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let op2 :=
          (BitVec.slice __opcode 12 4)
        let Rs := (BitVec.slice __opcode 16 5)
        let op1 :=
          (BitVec.slice __opcode 22 2)
        let sz := (BitVec.slice __opcode 30 2)
        (decode_cpyptwn_aarch64_instrs_memory_mcpymset_cpy
          Rd Rn op2 Rs op1 sz)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b011101#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b010001#6 : (BitVec 6))))) : Bool) : Bool), 164, (do
        let Rd :=
          (BitVec.slice __opcode 0 5)
        let Rn :=
          (BitVec.slice __opcode 5 5)
        let op2 :=
          (BitVec.slice __opcode 12 4)
        let Rs :=
          (BitVec.slice __opcode 16 5)
        let op1 :=
          (BitVec.slice __opcode 22 2)
        let sz :=
          (BitVec.slice __opcode 30 2)
        (decode_cpypwn_aarch64_instrs_memory_mcpymset_cpy
          Rd Rn op2 Rs op1 sz)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b011101#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000101#6 : (BitVec 6))))) : Bool) : Bool), 165, (do
        let Rd :=
          (BitVec.slice __opcode 0 5)
        let Rn :=
          (BitVec.slice __opcode 5 5)
        let op2 :=
          (BitVec.slice __opcode 12 4)
        let Rs :=
          (BitVec.slice __opcode 16 5)
        let op1 :=
          (BitVec.slice __opcode 22 2)
        let sz :=
          (BitVec.slice __opcode 30 2)
        (decode_cpypwt_aarch64_instrs_memory_mcpymset_cpy
          Rd Rn op2 Rs op1 sz)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b011101#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b110101#6 : (BitVec 6))))) : Bool) : Bool), 166, (do
        let Rd :=
          (BitVec.slice __opcode 0
            5)
        let Rn :=
          (BitVec.slice __opcode 5
            5)
        let op2 :=
          (BitVec.slice __opcode
            12 4)
        let Rs :=
          (BitVec.slice __opcode
            16 5)
        let op1 :=
          (BitVec.slice __opcode
            22 2)
        let sz :=
          (BitVec.slice __opcode
            30 2)
        (decode_cpypwtn_aarch64_instrs_memory_mcpymset_cpy
          Rd Rn op2 Rs op1 sz)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b011101#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b100101#6 : (BitVec 6))))) : Bool) : Bool), 167, (do
        let Rd :=
          (BitVec.slice
            __opcode 0 5)
        let Rn :=
          (BitVec.slice
            __opcode 5 5)
        let op2 :=
          (BitVec.slice
            __opcode 12 4)
        let Rs :=
          (BitVec.slice
            __opcode 16 5)
        let op1 :=
          (BitVec.slice
            __opcode 22 2)
        let sz :=
          (BitVec.slice
            __opcode 30 2)
        (decode_cpypwtrn_aarch64_instrs_memory_mcpymset_cpy
          Rd Rn op2 Rs op1 sz)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b011101#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b010101#6 : (BitVec 6))))) : Bool) : Bool), 168, (do
        let Rd :=
          (BitVec.slice
            __opcode 0 5)
        let Rn :=
          (BitVec.slice
            __opcode 5 5)
        let op2 :=
          (BitVec.slice
            __opcode 12 4)
        let Rs :=
          (BitVec.slice
            __opcode 16 5)
        let op1 :=
          (BitVec.slice
            __opcode 22 2)
        let sz :=
          (BitVec.slice
            __opcode 30 2)
        (decode_cpypwtwn_aarch64_instrs_memory_mcpymset_cpy
          Rd Rn op2 Rs op1
          sz)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b011001#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000001#6 : (BitVec 6))))) : Bool) : Bool), 169, (do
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
        let op1 :=
          (BitVec.slice
            __opcode
            22 2)
        let sz :=
          (BitVec.slice
            __opcode
            30 2)
        (decode_cpyfp_aarch64_instrs_memory_mcpymset_cpyf
          Rd Rn op2 Rs
          op1 sz)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b011001#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b110001#6 : (BitVec 6))))) : Bool) : Bool), 170, (do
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
        let op1 :=
          (BitVec.slice
            __opcode
            22 2)
        let sz :=
          (BitVec.slice
            __opcode
            30 2)
        (decode_cpyfpn_aarch64_instrs_memory_mcpymset_cpyf
          Rd Rn
          op2 Rs
          op1 sz)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b011001#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b100001#6 : (BitVec 6))))) : Bool) : Bool), 171, (do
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
        let op1 :=
          (BitVec.slice
            __opcode
            22
            2)
        let sz :=
          (BitVec.slice
            __opcode
            30
            2)
        (decode_cpyfprn_aarch64_instrs_memory_mcpymset_cpyf
          Rd
          Rn
          op2
          Rs
          op1
          sz)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b011001#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001001#6 : (BitVec 6))))) : Bool) : Bool), 172, (do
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
        let op1 :=
          (BitVec.slice
            __opcode
            22
            2)
        let sz :=
          (BitVec.slice
            __opcode
            30
            2)
        (decode_cpyfprt_aarch64_instrs_memory_mcpymset_cpyf
          Rd
          Rn
          op2
          Rs
          op1
          sz)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b011001#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111001#6 : (BitVec 6))))) : Bool) : Bool), 173, (do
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
        let op1 :=
          (BitVec.slice
            __opcode
            22
            2)
        let sz :=
          (BitVec.slice
            __opcode
            30
            2)
        (decode_cpyfprtn_aarch64_instrs_memory_mcpymset_cpyf
          Rd
          Rn
          op2
          Rs
          op1
          sz)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b011001#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b101001#6 : (BitVec 6))))) : Bool) : Bool), 174, (do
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
        let op1 :=
          (BitVec.slice
            __opcode
            22
            2)
        let sz :=
          (BitVec.slice
            __opcode
            30
            2)
        (decode_cpyfprtrn_aarch64_instrs_memory_mcpymset_cpyf
          Rd
          Rn
          op2
          Rs
          op1
          sz)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b011001#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b011001#6 : (BitVec 6))))) : Bool) : Bool), 175, (do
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
        let op1 :=
          (BitVec.slice
            __opcode
            22
            2)
        let sz :=
          (BitVec.slice
            __opcode
            30
            2)
        (decode_cpyfprtwn_aarch64_instrs_memory_mcpymset_cpyf
          Rd
          Rn
          op2
          Rs
          op1
          sz)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b011001#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001101#6 : (BitVec 6))))) : Bool) : Bool), 176, (do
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
        let op1 :=
          (BitVec.slice
            __opcode
            22
            2)
        let sz :=
          (BitVec.slice
            __opcode
            30
            2)
        (decode_cpyfpt_aarch64_instrs_memory_mcpymset_cpyf
          Rd
          Rn
          op2
          Rs
          op1
          sz)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b011001#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111101#6 : (BitVec 6))))) : Bool) : Bool), 177, (do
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
        let op1 :=
          (BitVec.slice
            __opcode
            22
            2)
        let sz :=
          (BitVec.slice
            __opcode
            30
            2)
        (decode_cpyfptn_aarch64_instrs_memory_mcpymset_cpyf
          Rd
          Rn
          op2
          Rs
          op1
          sz)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b011001#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b101101#6 : (BitVec 6))))) : Bool) : Bool), 178, (do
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
        let op1 :=
          (BitVec.slice
            __opcode
            22
            2)
        let sz :=
          (BitVec.slice
            __opcode
            30
            2)
        (decode_cpyfptrn_aarch64_instrs_memory_mcpymset_cpyf
          Rd
          Rn
          op2
          Rs
          op1
          sz)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b011001#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b011101#6 : (BitVec 6))))) : Bool) : Bool), 179, (do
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
        let op1 :=
          (BitVec.slice
            __opcode
            22
            2)
        let sz :=
          (BitVec.slice
            __opcode
            30
            2)
        (decode_cpyfptwn_aarch64_instrs_memory_mcpymset_cpyf
          Rd
          Rn
          op2
          Rs
          op1
          sz)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b011001#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b010001#6 : (BitVec 6))))) : Bool) : Bool), 180, (do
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
        let op1 :=
          (BitVec.slice
            __opcode
            22
            2)
        let sz :=
          (BitVec.slice
            __opcode
            30
            2)
        (decode_cpyfpwn_aarch64_instrs_memory_mcpymset_cpyf
          Rd
          Rn
          op2
          Rs
          op1
          sz)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b011001#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000101#6 : (BitVec 6))))) : Bool) : Bool), 181, (do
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
        let op1 :=
          (BitVec.slice
            __opcode
            22
            2)
        let sz :=
          (BitVec.slice
            __opcode
            30
            2)
        (decode_cpyfpwt_aarch64_instrs_memory_mcpymset_cpyf
          Rd
          Rn
          op2
          Rs
          op1
          sz)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b011001#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b110101#6 : (BitVec 6))))) : Bool) : Bool), 182, (do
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
        let op1 :=
          (BitVec.slice
            __opcode
            22
            2)
        let sz :=
          (BitVec.slice
            __opcode
            30
            2)
        (decode_cpyfpwtn_aarch64_instrs_memory_mcpymset_cpyf
          Rd
          Rn
          op2
          Rs
          op1
          sz)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b011001#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b100101#6 : (BitVec 6))))) : Bool) : Bool), 183, (do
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
        let op1 :=
          (BitVec.slice
            __opcode
            22
            2)
        let sz :=
          (BitVec.slice
            __opcode
            30
            2)
        (decode_cpyfpwtrn_aarch64_instrs_memory_mcpymset_cpyf
          Rd
          Rn
          op2
          Rs
          op1
          sz)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 29 24)) == (0b011001#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b010101#6 : (BitVec 6))))) : Bool) : Bool), 184, (do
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
        let op1 :=
          (BitVec.slice
            __opcode
            22
            2)
        let sz :=
          (BitVec.slice
            __opcode
            30
            2)
        (decode_cpyfpwtwn_aarch64_instrs_memory_mcpymset_cpyf
          Rd
          Rn
          op2
          Rs
          op1
          sz)
        (pure false))⟩ ]

end
end IsaWitness.Std.Cycle.RegistryV2.Model
