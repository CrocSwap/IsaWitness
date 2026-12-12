/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Site
public import ArmFull.Fn.M1491

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.exception

def sMESeg5Sites (real : Type) [SailReal real] (__opcode : BitVec 32) : List (Site Bool) := [
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA16#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b000#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 3 3)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 2377, (do
        let imm4 := (BitVec.slice __opcode 16 4)
        let msz := (BitVec.slice __opcode 13 2)
        let PNg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let T := (BitVec.slice __opcode 4 1)
        let N := (BitVec.slice __opcode 3 1)
        let Zt := (BitVec.slice __opcode 0 3)
        (decode_ST1B_MZx_P_BI_2x8 imm4 msz PNg Rn T N Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA16#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b001#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 3 3)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 2378, (do
        let imm4 := (BitVec.slice __opcode 16 4)
        let msz := (BitVec.slice __opcode 13 2)
        let PNg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let T := (BitVec.slice __opcode 4 1)
        let N := (BitVec.slice __opcode 3 1)
        let Zt := (BitVec.slice __opcode 0 3)
        (decode_ST1H_MZx_P_BI_2x8 imm4 msz PNg Rn T N Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA16#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b010#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 3 3)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 2379, (do
        let imm4 := (BitVec.slice __opcode 16 4)
        let msz := (BitVec.slice __opcode 13 2)
        let PNg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let T := (BitVec.slice __opcode 4 1)
        let N := (BitVec.slice __opcode 3 1)
        let Zt := (BitVec.slice __opcode 0 3)
        (decode_ST1W_MZx_P_BI_2x8 imm4 msz PNg Rn T N Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA16#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b011#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 3 3)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 2380, (do
        let imm4 := (BitVec.slice __opcode 16 4)
        let msz := (BitVec.slice __opcode 13 2)
        let PNg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let T := (BitVec.slice __opcode 4 1)
        let N := (BitVec.slice __opcode 3 1)
        let Zt := (BitVec.slice __opcode 0 3)
        (decode_ST1D_MZx_P_BI_2x8 imm4 msz PNg Rn T N Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA16#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b100#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 3 2)) == (0b00#2 : (BitVec 2))))) : Bool) : Bool), 2381, (do
        let imm4 := (BitVec.slice __opcode 16 4)
        let msz := (BitVec.slice __opcode 13 2)
        let PNg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let T := (BitVec.slice __opcode 4 1)
        let N := (BitVec.slice __opcode 3 1)
        let Zt := (BitVec.slice __opcode 0 2)
        (decode_ST1B_MZx_P_BI_4x4 imm4 msz PNg Rn T N Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA16#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b101#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 3 2)) == (0b00#2 : (BitVec 2))))) : Bool) : Bool), 2382, (do
        let imm4 := (BitVec.slice __opcode 16 4)
        let msz := (BitVec.slice __opcode 13 2)
        let PNg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let T := (BitVec.slice __opcode 4 1)
        let N := (BitVec.slice __opcode 3 1)
        let Zt := (BitVec.slice __opcode 0 2)
        (decode_ST1H_MZx_P_BI_4x4 imm4 msz PNg Rn T N Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA16#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b110#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 3 2)) == (0b00#2 : (BitVec 2))))) : Bool) : Bool), 2383, (do
        let imm4 := (BitVec.slice __opcode 16 4)
        let msz := (BitVec.slice __opcode 13 2)
        let PNg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let T := (BitVec.slice __opcode 4 1)
        let N := (BitVec.slice __opcode 3 1)
        let Zt := (BitVec.slice __opcode 0 2)
        (decode_ST1W_MZx_P_BI_4x4 imm4 msz PNg Rn T N Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA16#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b111#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 3 2)) == (0b00#2 : (BitVec 2))))) : Bool) : Bool), 2384, (do
        let imm4 := (BitVec.slice __opcode 16 4)
        let msz := (BitVec.slice __opcode 13 2)
        let PNg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let T := (BitVec.slice __opcode 4 1)
        let N := (BitVec.slice __opcode 3 1)
        let Zt := (BitVec.slice __opcode 0 2)
        (decode_ST1D_MZx_P_BI_4x4 imm4 msz PNg Rn T N Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA16#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b000#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 3 3)) == (1#1 : (BitVec 1))))) : Bool) : Bool), 2385, (do
        let imm4 := (BitVec.slice __opcode 16 4)
        let msz := (BitVec.slice __opcode 13 2)
        let PNg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let T := (BitVec.slice __opcode 4 1)
        let N := (BitVec.slice __opcode 3 1)
        let Zt := (BitVec.slice __opcode 0 3)
        (decode_STNT1B_MZx_P_BI_2x8 imm4 msz PNg Rn T N Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA16#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b001#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 3 3)) == (1#1 : (BitVec 1))))) : Bool) : Bool), 2386, (do
        let imm4 := (BitVec.slice __opcode 16 4)
        let msz := (BitVec.slice __opcode 13 2)
        let PNg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let T := (BitVec.slice __opcode 4 1)
        let N := (BitVec.slice __opcode 3 1)
        let Zt := (BitVec.slice __opcode 0 3)
        (decode_STNT1H_MZx_P_BI_2x8 imm4 msz PNg Rn T N Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA16#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b010#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 3 3)) == (1#1 : (BitVec 1))))) : Bool) : Bool), 2387, (do
        let imm4 := (BitVec.slice __opcode 16 4)
        let msz := (BitVec.slice __opcode 13 2)
        let PNg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let T := (BitVec.slice __opcode 4 1)
        let N := (BitVec.slice __opcode 3 1)
        let Zt := (BitVec.slice __opcode 0 3)
        (decode_STNT1W_MZx_P_BI_2x8 imm4 msz PNg Rn T N Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA16#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b011#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 3 3)) == (1#1 : (BitVec 1))))) : Bool) : Bool), 2388, (do
        let imm4 := (BitVec.slice __opcode 16 4)
        let msz := (BitVec.slice __opcode 13 2)
        let PNg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let T := (BitVec.slice __opcode 4 1)
        let N := (BitVec.slice __opcode 3 1)
        let Zt := (BitVec.slice __opcode 0 3)
        (decode_STNT1D_MZx_P_BI_2x8 imm4 msz PNg Rn T N Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA16#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b100#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 3 2)) == (0b10#2 : (BitVec 2))))) : Bool) : Bool), 2389, (do
        let imm4 := (BitVec.slice __opcode 16 4)
        let msz := (BitVec.slice __opcode 13 2)
        let PNg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let T := (BitVec.slice __opcode 4 1)
        let N := (BitVec.slice __opcode 3 1)
        let Zt := (BitVec.slice __opcode 0 2)
        (decode_STNT1B_MZx_P_BI_4x4 imm4 msz PNg Rn T
          N Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA16#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b101#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 3 2)) == (0b10#2 : (BitVec 2))))) : Bool) : Bool), 2390, (do
        let imm4 := (BitVec.slice __opcode 16 4)
        let msz := (BitVec.slice __opcode 13 2)
        let PNg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let T := (BitVec.slice __opcode 4 1)
        let N := (BitVec.slice __opcode 3 1)
        let Zt := (BitVec.slice __opcode 0 2)
        (decode_STNT1H_MZx_P_BI_4x4 imm4 msz PNg
          Rn T N Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA16#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b110#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 3 2)) == (0b10#2 : (BitVec 2))))) : Bool) : Bool), 2391, (do
        let imm4 :=
          (BitVec.slice __opcode 16 4)
        let msz :=
          (BitVec.slice __opcode 13 2)
        let PNg :=
          (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let T := (BitVec.slice __opcode 4 1)
        let N := (BitVec.slice __opcode 3 1)
        let Zt := (BitVec.slice __opcode 0 2)
        (decode_STNT1W_MZx_P_BI_4x4 imm4 msz
          PNg Rn T N Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA16#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b111#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 3 2)) == (0b10#2 : (BitVec 2))))) : Bool) : Bool), 2392, (do
        let imm4 :=
          (BitVec.slice __opcode 16 4)
        let msz :=
          (BitVec.slice __opcode 13 2)
        let PNg :=
          (BitVec.slice __opcode 10 3)
        let Rn :=
          (BitVec.slice __opcode 5 5)
        let T :=
          (BitVec.slice __opcode 4 1)
        let N :=
          (BitVec.slice __opcode 3 1)
        let Zt :=
          (BitVec.slice __opcode 0 2)
        (decode_STNT1D_MZx_P_BI_4x4 imm4
          msz PNg Rn T N Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b110000011#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 21 15)) == (0b1000000#7 : (BitVec 7))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b111#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 5 3)) == (0b000#3 : (BitVec 3)))))) : Bool) : Bool), 2393, (do
        let sz :=
          (BitVec.slice __opcode 22 1)
        let Rv :=
          (BitVec.slice __opcode 13 2)
        let Zm :=
          (BitVec.slice __opcode 6 4)
        let S :=
          (BitVec.slice __opcode 3 1)
        let off3 :=
          (BitVec.slice __opcode 0 3)
        (decode_FADD_ZA_ZW_2x2 (real := real) sz Rv
          Zm S off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b110000011#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 21 15)) == (0b1000000#7 : (BitVec 7))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b111#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 5 3)) == (0b001#3 : (BitVec 3)))))) : Bool) : Bool), 2394, (do
        let sz :=
          (BitVec.slice __opcode
            22 1)
        let Rv :=
          (BitVec.slice __opcode
            13 2)
        let Zm :=
          (BitVec.slice __opcode 6
            4)
        let S :=
          (BitVec.slice __opcode 3
            1)
        let off3 :=
          (BitVec.slice __opcode 0
            3)
        (decode_FSUB_ZA_ZW_2x2 (real := real) sz
          Rv Zm S off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b110000011#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 21 15)) == (0b1000010#7 : (BitVec 7))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b111#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 6 3)) == (0x0#4 : (BitVec 4)))))) : Bool) : Bool), 2395, (do
        let sz :=
          (BitVec.slice
            __opcode 22 1)
        let Rv :=
          (BitVec.slice
            __opcode 13 2)
        let Zm :=
          (BitVec.slice
            __opcode 7 3)
        let S :=
          (BitVec.slice
            __opcode 3 1)
        let off3 :=
          (BitVec.slice
            __opcode 0 3)
        (decode_FADD_ZA_ZW_4x4 (real := real)
          sz Rv Zm S off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b110000011#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 21 15)) == (0b1000010#7 : (BitVec 7))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b111#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 6 3)) == (0x1#4 : (BitVec 4)))))) : Bool) : Bool), 2396, (do
        let sz :=
          (BitVec.slice
            __opcode 22 1)
        let Rv :=
          (BitVec.slice
            __opcode 13 2)
        let Zm :=
          (BitVec.slice
            __opcode 7 3)
        let S :=
          (BitVec.slice
            __opcode 3 1)
        let off3 :=
          (BitVec.slice
            __opcode 0 3)
        (decode_FSUB_ZA_ZW_4x4 (real := real)
          sz Rv Zm S off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b110000011#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 16 15)) == (0b00#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b110#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 5 3)) == (0b000#3 : (BitVec 3))))))) : Bool) : Bool), 2397, (do
        let sz :=
          (BitVec.slice
            __opcode
            22 1)
        let Zm :=
          (BitVec.slice
            __opcode
            17 4)
        let Rv :=
          (BitVec.slice
            __opcode
            13 2)
        let Zn :=
          (BitVec.slice
            __opcode 6
            4)
        let S :=
          (BitVec.slice
            __opcode 3
            1)
        let off3 :=
          (BitVec.slice
            __opcode 0
            3)
        (decode_FMLA_ZA_ZZW_2x2 (real := real)
          sz Zm Rv Zn
          S off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b110000011#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 16 15)) == (0b00#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b110#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 5 3)) == (0b001#3 : (BitVec 3))))))) : Bool) : Bool), 2398, (do
        let sz :=
          (BitVec.slice
            __opcode
            22 1)
        let Zm :=
          (BitVec.slice
            __opcode
            17 4)
        let Rv :=
          (BitVec.slice
            __opcode
            13 2)
        let Zn :=
          (BitVec.slice
            __opcode
            6 4)
        let S :=
          (BitVec.slice
            __opcode
            3 1)
        let off3 :=
          (BitVec.slice
            __opcode
            0 3)
        (decode_FMLS_ZA_ZZW_2x2 (real := real)
          sz Zm Rv
          Zn S
          off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b110000010#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 21 20)) == (0b10#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b110#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 4 3)) == (0b00#2 : (BitVec 2))))))) : Bool) : Bool), 2399, (do
        let sz :=
          (BitVec.slice
            __opcode
            22
            1)
        let Zm :=
          (BitVec.slice
            __opcode
            16
            4)
        let Rv :=
          (BitVec.slice
            __opcode
            13
            2)
        let Zn :=
          (BitVec.slice
            __opcode
            5
            5)
        let S :=
          (BitVec.slice
            __opcode
            3
            1)
        let off3 :=
          (BitVec.slice
            __opcode
            0
            3)
        (decode_FMLA_ZA_ZZV_2x1 (real := real)
          sz
          Zm
          Rv
          Zn S
          off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b110000010#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 21 20)) == (0b10#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b110#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 4 3)) == (0b01#2 : (BitVec 2))))))) : Bool) : Bool), 2400, (do
        let sz :=
          (BitVec.slice
            __opcode
            22
            1)
        let Zm :=
          (BitVec.slice
            __opcode
            16
            4)
        let Rv :=
          (BitVec.slice
            __opcode
            13
            2)
        let Zn :=
          (BitVec.slice
            __opcode
            5
            5)
        let S :=
          (BitVec.slice
            __opcode
            3
            1)
        let off3 :=
          (BitVec.slice
            __opcode
            0
            3)
        (decode_FMLS_ZA_ZZV_2x1 (real := real)
          sz
          Zm
          Rv
          Zn
          S
          off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b110000011#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 17 15)) == (0b010#3 : (BitVec 3))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b110#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 6 3)) == (0x0#4 : (BitVec 4))))))) : Bool) : Bool), 2401, (do
        let sz :=
          (BitVec.slice
            __opcode
            22
            1)
        let Zm :=
          (BitVec.slice
            __opcode
            18
            3)
        let Rv :=
          (BitVec.slice
            __opcode
            13
            2)
        let Zn :=
          (BitVec.slice
            __opcode
            7
            3)
        let S :=
          (BitVec.slice
            __opcode
            3
            1)
        let off3 :=
          (BitVec.slice
            __opcode
            0
            3)
        (decode_FMLA_ZA_ZZW_4x4 (real := real)
          sz
          Zm
          Rv
          Zn
          S
          off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b110000011#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 17 15)) == (0b010#3 : (BitVec 3))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b110#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 6 3)) == (0x1#4 : (BitVec 4))))))) : Bool) : Bool), 2402, (do
        let sz :=
          (BitVec.slice
            __opcode
            22
            1)
        let Zm :=
          (BitVec.slice
            __opcode
            18
            3)
        let Rv :=
          (BitVec.slice
            __opcode
            13
            2)
        let Zn :=
          (BitVec.slice
            __opcode
            7
            3)
        let S :=
          (BitVec.slice
            __opcode
            3
            1)
        let off3 :=
          (BitVec.slice
            __opcode
            0
            3)
        (decode_FMLS_ZA_ZZW_4x4 (real := real)
          sz
          Zm
          Rv
          Zn
          S
          off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b110000010#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 21 20)) == (0b11#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b110#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 4 3)) == (0b00#2 : (BitVec 2))))))) : Bool) : Bool), 2403, (do
        let sz :=
          (BitVec.slice
            __opcode
            22
            1)
        let Zm :=
          (BitVec.slice
            __opcode
            16
            4)
        let Rv :=
          (BitVec.slice
            __opcode
            13
            2)
        let Zn :=
          (BitVec.slice
            __opcode
            5
            5)
        let S :=
          (BitVec.slice
            __opcode
            3
            1)
        let off3 :=
          (BitVec.slice
            __opcode
            0
            3)
        (decode_FMLA_ZA_ZZV_4x1 (real := real)
          sz
          Zm
          Rv
          Zn
          S
          off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b110000010#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 21 20)) == (0b11#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b110#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 4 3)) == (0b01#2 : (BitVec 2))))))) : Bool) : Bool), 2404, (do
        let sz :=
          (BitVec.slice
            __opcode
            22
            1)
        let Zm :=
          (BitVec.slice
            __opcode
            16
            4)
        let Rv :=
          (BitVec.slice
            __opcode
            13
            2)
        let Zn :=
          (BitVec.slice
            __opcode
            5
            5)
        let S :=
          (BitVec.slice
            __opcode
            3
            1)
        let off3 :=
          (BitVec.slice
            __opcode
            0
            3)
        (decode_FMLS_ZA_ZZV_4x1 (real := real)
          sz
          Zm
          Rv
          Zn
          S
          off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC15#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 12 12)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 5 3)) == (0b000#3 : (BitVec 3)))))) : Bool) : Bool), 2405, (do
        let Zm :=
          (BitVec.slice
            __opcode
            16
            4)
        let Rv :=
          (BitVec.slice
            __opcode
            13
            2)
        let i2 :=
          (BitVec.slice
            __opcode
            10
            2)
        let Zn :=
          (BitVec.slice
            __opcode
            6
            4)
        let S :=
          (BitVec.slice
            __opcode
            4
            1)
        let off3 :=
          (BitVec.slice
            __opcode
            0
            3)
        (decode_FMLA_ZA_ZZi_S2xi (real := real)
          Zm
          Rv
          i2
          Zn
          S
          off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC15#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 12 12)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 5 3)) == (0b010#3 : (BitVec 3)))))) : Bool) : Bool), 2406, (do
        let Zm :=
          (BitVec.slice
            __opcode
            16
            4)
        let Rv :=
          (BitVec.slice
            __opcode
            13
            2)
        let i2 :=
          (BitVec.slice
            __opcode
            10
            2)
        let Zn :=
          (BitVec.slice
            __opcode
            6
            4)
        let S :=
          (BitVec.slice
            __opcode
            4
            1)
        let off3 :=
          (BitVec.slice
            __opcode
            0
            3)
        (decode_FMLS_ZA_ZZi_S2xi (real := real)
          Zm
          Rv
          i2
          Zn
          S
          off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC1D#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 12 11)) == (0b00#2 : (BitVec 2))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 5 3)) == (0b000#3 : (BitVec 3)))))) : Bool) : Bool), 2407, (do
        let Zm :=
          (BitVec.slice
            __opcode
            16
            4)
        let Rv :=
          (BitVec.slice
            __opcode
            13
            2)
        let i1 :=
          (BitVec.slice
            __opcode
            10
            1)
        let Zn :=
          (BitVec.slice
            __opcode
            6
            4)
        let S :=
          (BitVec.slice
            __opcode
            4
            1)
        let off3 :=
          (BitVec.slice
            __opcode
            0
            3)
        (decode_FMLA_ZA_ZZi_D2xi (real := real)
          Zm
          Rv
          i1
          Zn
          S
          off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC1D#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 12 11)) == (0b00#2 : (BitVec 2))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 5 3)) == (0b010#3 : (BitVec 3)))))) : Bool) : Bool), 2408, (do
        let Zm :=
          (BitVec.slice
            __opcode
            16
            4)
        let Rv :=
          (BitVec.slice
            __opcode
            13
            2)
        let i1 :=
          (BitVec.slice
            __opcode
            10
            1)
        let Zn :=
          (BitVec.slice
            __opcode
            6
            4)
        let S :=
          (BitVec.slice
            __opcode
            4
            1)
        let off3 :=
          (BitVec.slice
            __opcode
            0
            3)
        (decode_FMLS_ZA_ZZi_D2xi (real := real)
          Zm
          Rv
          i1
          Zn
          S
          off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC15#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 12 12)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 6 3)) == (0x0#4 : (BitVec 4)))))) : Bool) : Bool), 2409, (do
        let Zm :=
          (BitVec.slice
            __opcode
            16
            4)
        let Rv :=
          (BitVec.slice
            __opcode
            13
            2)
        let i2 :=
          (BitVec.slice
            __opcode
            10
            2)
        let Zn :=
          (BitVec.slice
            __opcode
            7
            3)
        let S :=
          (BitVec.slice
            __opcode
            4
            1)
        let off3 :=
          (BitVec.slice
            __opcode
            0
            3)
        (decode_FMLA_ZA_ZZi_S4xi (real := real)
          Zm
          Rv
          i2
          Zn
          S
          off3)
        (pure false))⟩ ]

end
end IsaWitness.Std.Cycle.RegistryV2.Model
