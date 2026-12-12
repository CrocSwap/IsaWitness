/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Site
public import ArmFull.Fn.M1079

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.exception

def sMESeg10Sites (__opcode : BitVec 32) : List (Site Bool) := [
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b110000010#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 21 20)) == (0b10#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b001#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 4 2)) == (0b000#3 : (BitVec 3))))))) : Bool) : Bool), 2557, (do
        let sz := (BitVec.slice __opcode 22 1)
        let Zm := (BitVec.slice __opcode 16 4)
        let Rv := (BitVec.slice __opcode 13 2)
        let Zn := (BitVec.slice __opcode 5 5)
        let U := (BitVec.slice __opcode 4 1)
        let S := (BitVec.slice __opcode 3 1)
        let off2 := (BitVec.slice __opcode 0 2)
        (decode_SMLALL_ZA_ZZV_1 sz Zm Rv Zn U S off2)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b110000010#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 21 20)) == (0b10#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b001#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 4 2)) == (0b010#3 : (BitVec 3))))))) : Bool) : Bool), 2558, (do
        let sz := (BitVec.slice __opcode 22 1)
        let Zm := (BitVec.slice __opcode 16 4)
        let Rv := (BitVec.slice __opcode 13 2)
        let Zn := (BitVec.slice __opcode 5 5)
        let U := (BitVec.slice __opcode 4 1)
        let S := (BitVec.slice __opcode 3 1)
        let off2 := (BitVec.slice __opcode 0 2)
        (decode_SMLSLL_ZA_ZZV_1 sz Zm Rv Zn U S off2)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC12#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b001#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 4 2)) == (0b001#3 : (BitVec 3)))))) : Bool) : Bool), 2559, (do
        let sz := (BitVec.slice __opcode 22 1)
        let Zm := (BitVec.slice __opcode 16 4)
        let Rv := (BitVec.slice __opcode 13 2)
        let Zn := (BitVec.slice __opcode 5 5)
        let U := (BitVec.slice __opcode 4 1)
        let S := (BitVec.slice __opcode 3 1)
        let off2 := (BitVec.slice __opcode 0 2)
        (decode_USMLALL_ZA_ZZV_S sz Zm Rv Zn U S off2)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b110000011#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 16 15)) == (0b00#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b000#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 5) (Sail.BitVec.extractLsb __opcode 5 1)) == (0b01000#5 : (BitVec 5))))))) : Bool) : Bool), 2560, (do
        let sz := (BitVec.slice __opcode 22 1)
        let Zm := (BitVec.slice __opcode 17 4)
        let Rv := (BitVec.slice __opcode 13 2)
        let Zn := (BitVec.slice __opcode 6 4)
        let U := (BitVec.slice __opcode 4 1)
        let S := (BitVec.slice __opcode 3 1)
        let o1 := (BitVec.slice __opcode 0 1)
        (decode_UMLALL_ZA_ZZW_2x2 sz Zm Rv Zn U S o1)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b110000011#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 16 15)) == (0b00#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b000#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 5) (Sail.BitVec.extractLsb __opcode 5 1)) == (0b01100#5 : (BitVec 5))))))) : Bool) : Bool), 2561, (do
        let sz := (BitVec.slice __opcode 22 1)
        let Zm := (BitVec.slice __opcode 17 4)
        let Rv := (BitVec.slice __opcode 13 2)
        let Zn := (BitVec.slice __opcode 6 4)
        let U := (BitVec.slice __opcode 4 1)
        let S := (BitVec.slice __opcode 3 1)
        let o1 := (BitVec.slice __opcode 0 1)
        (decode_UMLSLL_ZA_ZZW_2x2 sz Zm Rv Zn U S o1)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b110000011#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 16 15)) == (0b00#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b000#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 5) (Sail.BitVec.extractLsb __opcode 5 1)) == (0b00000#5 : (BitVec 5))))))) : Bool) : Bool), 2562, (do
        let sz := (BitVec.slice __opcode 22 1)
        let Zm := (BitVec.slice __opcode 17 4)
        let Rv := (BitVec.slice __opcode 13 2)
        let Zn := (BitVec.slice __opcode 6 4)
        let U := (BitVec.slice __opcode 4 1)
        let S := (BitVec.slice __opcode 3 1)
        let o1 := (BitVec.slice __opcode 0 1)
        (decode_SMLALL_ZA_ZZW_2x2 sz Zm Rv Zn U S o1)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b110000011#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 16 15)) == (0b00#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b000#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 5) (Sail.BitVec.extractLsb __opcode 5 1)) == (0b00100#5 : (BitVec 5))))))) : Bool) : Bool), 2563, (do
        let sz := (BitVec.slice __opcode 22 1)
        let Zm := (BitVec.slice __opcode 17 4)
        let Rv := (BitVec.slice __opcode 13 2)
        let Zn := (BitVec.slice __opcode 6 4)
        let U := (BitVec.slice __opcode 4 1)
        let S := (BitVec.slice __opcode 3 1)
        let o1 := (BitVec.slice __opcode 0 1)
        (decode_SMLSLL_ZA_ZZW_2x2 sz Zm Rv Zn U S o1)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11000001101#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 16 15)) == (0b00#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b000#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 5) (Sail.BitVec.extractLsb __opcode 5 1)) == (0b00010#5 : (BitVec 5)))))) : Bool) : Bool), 2564, (do
        let sz := (BitVec.slice __opcode 22 1)
        let Zm := (BitVec.slice __opcode 17 4)
        let Rv := (BitVec.slice __opcode 13 2)
        let Zn := (BitVec.slice __opcode 6 4)
        let U := (BitVec.slice __opcode 4 1)
        let S := (BitVec.slice __opcode 3 1)
        let o1 := (BitVec.slice __opcode 0 1)
        (decode_USMLALL_ZA_ZZW_S2x2 sz Zm Rv Zn U S o1)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b110000010#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 21 20)) == (0b10#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b000#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 4 1)) == (0x8#4 : (BitVec 4))))))) : Bool) : Bool), 2565, (do
        let sz := (BitVec.slice __opcode 22 1)
        let Zm := (BitVec.slice __opcode 16 4)
        let Rv := (BitVec.slice __opcode 13 2)
        let Zn := (BitVec.slice __opcode 5 5)
        let U := (BitVec.slice __opcode 4 1)
        let S := (BitVec.slice __opcode 3 1)
        let o1 := (BitVec.slice __opcode 0 1)
        (decode_UMLALL_ZA_ZZV_2x1 sz Zm Rv Zn U S o1)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b110000010#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 21 20)) == (0b10#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b000#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 4 1)) == (0xC#4 : (BitVec 4))))))) : Bool) : Bool), 2566, (do
        let sz := (BitVec.slice __opcode 22 1)
        let Zm := (BitVec.slice __opcode 16 4)
        let Rv := (BitVec.slice __opcode 13 2)
        let Zn := (BitVec.slice __opcode 5 5)
        let U := (BitVec.slice __opcode 4 1)
        let S := (BitVec.slice __opcode 3 1)
        let o1 := (BitVec.slice __opcode 0 1)
        (decode_UMLSLL_ZA_ZZV_2x1 sz Zm Rv Zn U S o1)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b110000010#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 21 20)) == (0b10#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b000#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 4 1)) == (0x0#4 : (BitVec 4))))))) : Bool) : Bool), 2567, (do
        let sz := (BitVec.slice __opcode 22 1)
        let Zm := (BitVec.slice __opcode 16 4)
        let Rv := (BitVec.slice __opcode 13 2)
        let Zn := (BitVec.slice __opcode 5 5)
        let U := (BitVec.slice __opcode 4 1)
        let S := (BitVec.slice __opcode 3 1)
        let o1 := (BitVec.slice __opcode 0 1)
        (decode_SMLALL_ZA_ZZV_2x1 sz Zm Rv Zn U S o1)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b110000010#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 21 20)) == (0b10#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b000#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 4 1)) == (0x4#4 : (BitVec 4))))))) : Bool) : Bool), 2568, (do
        let sz := (BitVec.slice __opcode 22 1)
        let Zm := (BitVec.slice __opcode 16 4)
        let Rv := (BitVec.slice __opcode 13 2)
        let Zn := (BitVec.slice __opcode 5 5)
        let U := (BitVec.slice __opcode 4 1)
        let S := (BitVec.slice __opcode 3 1)
        let o1 := (BitVec.slice __opcode 0 1)
        (decode_SMLSLL_ZA_ZZV_2x1 sz Zm Rv Zn U S o1)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC12#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b000#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 4 1)) == (0x2#4 : (BitVec 4)))))) : Bool) : Bool), 2569, (do
        let sz := (BitVec.slice __opcode 22 1)
        let Zm := (BitVec.slice __opcode 16 4)
        let Rv := (BitVec.slice __opcode 13 2)
        let Zn := (BitVec.slice __opcode 5 5)
        let U := (BitVec.slice __opcode 4 1)
        let S := (BitVec.slice __opcode 3 1)
        let o1 := (BitVec.slice __opcode 0 1)
        (decode_USMLALL_ZA_ZZV_S2x1 sz Zm Rv Zn U S o1)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC12#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b000#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 4 1)) == (0xA#4 : (BitVec 4)))))) : Bool) : Bool), 2570, (do
        let sz := (BitVec.slice __opcode 22 1)
        let Zm := (BitVec.slice __opcode 16 4)
        let Rv := (BitVec.slice __opcode 13 2)
        let Zn := (BitVec.slice __opcode 5 5)
        let U := (BitVec.slice __opcode 4 1)
        let S := (BitVec.slice __opcode 3 1)
        let o1 := (BitVec.slice __opcode 0 1)
        (decode_SUMLALL_ZA_ZZV_S2x1 sz Zm Rv Zn U
          S o1)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b110000011#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 17 15)) == (0b010#3 : (BitVec 3))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b000#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 6 1)) == (0b001000#6 : (BitVec 6))))))) : Bool) : Bool), 2571, (do
        let sz := (BitVec.slice __opcode 22 1)
        let Zm := (BitVec.slice __opcode 18 3)
        let Rv := (BitVec.slice __opcode 13 2)
        let Zn := (BitVec.slice __opcode 7 3)
        let U := (BitVec.slice __opcode 4 1)
        let S := (BitVec.slice __opcode 3 1)
        let o1 := (BitVec.slice __opcode 0 1)
        (decode_UMLALL_ZA_ZZW_4x4 sz Zm Rv Zn
          U S o1)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b110000011#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 17 15)) == (0b010#3 : (BitVec 3))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b000#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 6 1)) == (0b001100#6 : (BitVec 6))))))) : Bool) : Bool), 2572, (do
        let sz :=
          (BitVec.slice __opcode 22 1)
        let Zm :=
          (BitVec.slice __opcode 18 3)
        let Rv :=
          (BitVec.slice __opcode 13 2)
        let Zn :=
          (BitVec.slice __opcode 7 3)
        let U :=
          (BitVec.slice __opcode 4 1)
        let S :=
          (BitVec.slice __opcode 3 1)
        let o1 :=
          (BitVec.slice __opcode 0 1)
        (decode_UMLSLL_ZA_ZZW_4x4 sz Zm Rv
          Zn U S o1)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b110000011#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 17 15)) == (0b010#3 : (BitVec 3))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b000#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 6 1)) == (0b000000#6 : (BitVec 6))))))) : Bool) : Bool), 2573, (do
        let sz :=
          (BitVec.slice __opcode 22 1)
        let Zm :=
          (BitVec.slice __opcode 18 3)
        let Rv :=
          (BitVec.slice __opcode 13 2)
        let Zn :=
          (BitVec.slice __opcode 7 3)
        let U :=
          (BitVec.slice __opcode 4 1)
        let S :=
          (BitVec.slice __opcode 3 1)
        let o1 :=
          (BitVec.slice __opcode 0 1)
        (decode_SMLALL_ZA_ZZW_4x4 sz
          Zm Rv Zn U S o1)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b110000011#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 17 15)) == (0b010#3 : (BitVec 3))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b000#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 6 1)) == (0b000100#6 : (BitVec 6))))))) : Bool) : Bool), 2574, (do
        let sz :=
          (BitVec.slice __opcode
            22 1)
        let Zm :=
          (BitVec.slice __opcode
            18 3)
        let Rv :=
          (BitVec.slice __opcode
            13 2)
        let Zn :=
          (BitVec.slice __opcode 7
            3)
        let U :=
          (BitVec.slice __opcode 4
            1)
        let S :=
          (BitVec.slice __opcode 3
            1)
        let o1 :=
          (BitVec.slice __opcode 0
            1)
        (decode_SMLSLL_ZA_ZZW_4x4
          sz Zm Rv Zn U S o1)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11000001101#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 17 15)) == (0b010#3 : (BitVec 3))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b000#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 6 1)) == (0b000010#6 : (BitVec 6)))))) : Bool) : Bool), 2575, (do
        let sz :=
          (BitVec.slice
            __opcode 22 1)
        let Zm :=
          (BitVec.slice
            __opcode 18 3)
        let Rv :=
          (BitVec.slice
            __opcode 13 2)
        let Zn :=
          (BitVec.slice
            __opcode 7 3)
        let U :=
          (BitVec.slice
            __opcode 4 1)
        let S :=
          (BitVec.slice
            __opcode 3 1)
        let o1 :=
          (BitVec.slice
            __opcode 0 1)
        (decode_USMLALL_ZA_ZZW_S4x4
          sz Zm Rv Zn U S o1)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b110000010#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 21 20)) == (0b11#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b000#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 4 1)) == (0x8#4 : (BitVec 4))))))) : Bool) : Bool), 2576, (do
        let sz :=
          (BitVec.slice
            __opcode 22 1)
        let Zm :=
          (BitVec.slice
            __opcode 16 4)
        let Rv :=
          (BitVec.slice
            __opcode 13 2)
        let Zn :=
          (BitVec.slice
            __opcode 5 5)
        let U :=
          (BitVec.slice
            __opcode 4 1)
        let S :=
          (BitVec.slice
            __opcode 3 1)
        let o1 :=
          (BitVec.slice
            __opcode 0 1)
        (decode_UMLALL_ZA_ZZV_4x1
          sz Zm Rv Zn U S
          o1)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b110000010#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 21 20)) == (0b11#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b000#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 4 1)) == (0xC#4 : (BitVec 4))))))) : Bool) : Bool), 2577, (do
        let sz :=
          (BitVec.slice
            __opcode
            22 1)
        let Zm :=
          (BitVec.slice
            __opcode
            16 4)
        let Rv :=
          (BitVec.slice
            __opcode
            13 2)
        let Zn :=
          (BitVec.slice
            __opcode 5
            5)
        let U :=
          (BitVec.slice
            __opcode 4
            1)
        let S :=
          (BitVec.slice
            __opcode 3
            1)
        let o1 :=
          (BitVec.slice
            __opcode 0
            1)
        (decode_UMLSLL_ZA_ZZV_4x1
          sz Zm Rv Zn
          U S o1)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b110000010#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 21 20)) == (0b11#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b000#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 4 1)) == (0x0#4 : (BitVec 4))))))) : Bool) : Bool), 2578, (do
        let sz :=
          (BitVec.slice
            __opcode
            22 1)
        let Zm :=
          (BitVec.slice
            __opcode
            16 4)
        let Rv :=
          (BitVec.slice
            __opcode
            13 2)
        let Zn :=
          (BitVec.slice
            __opcode
            5 5)
        let U :=
          (BitVec.slice
            __opcode
            4 1)
        let S :=
          (BitVec.slice
            __opcode
            3 1)
        let o1 :=
          (BitVec.slice
            __opcode
            0 1)
        (decode_SMLALL_ZA_ZZV_4x1
          sz Zm Rv
          Zn U S
          o1)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b110000010#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 21 20)) == (0b11#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b000#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 4 1)) == (0x4#4 : (BitVec 4))))))) : Bool) : Bool), 2579, (do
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
        let U :=
          (BitVec.slice
            __opcode
            4
            1)
        let S :=
          (BitVec.slice
            __opcode
            3
            1)
        let o1 :=
          (BitVec.slice
            __opcode
            0
            1)
        (decode_SMLSLL_ZA_ZZV_4x1
          sz
          Zm
          Rv
          Zn U
          S o1)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC13#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b000#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 4 1)) == (0x2#4 : (BitVec 4)))))) : Bool) : Bool), 2580, (do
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
        let U :=
          (BitVec.slice
            __opcode
            4
            1)
        let S :=
          (BitVec.slice
            __opcode
            3
            1)
        let o1 :=
          (BitVec.slice
            __opcode
            0
            1)
        (decode_USMLALL_ZA_ZZV_S4x1
          sz
          Zm
          Rv
          Zn
          U
          S
          o1)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC13#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b000#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 4 1)) == (0xA#4 : (BitVec 4)))))) : Bool) : Bool), 2581, (do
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
        let U :=
          (BitVec.slice
            __opcode
            4
            1)
        let S :=
          (BitVec.slice
            __opcode
            3
            1)
        let o1 :=
          (BitVec.slice
            __opcode
            0
            1)
        (decode_SUMLALL_ZA_ZZV_S4x1
          sz
          Zm
          Rv
          Zn
          U
          S
          o1)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC10#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 4 2)) == (0b100#3 : (BitVec 3)))) : Bool) : Bool), 2582, (do
        let Zm :=
          (BitVec.slice
            __opcode
            16
            4)
        let i4h :=
          (BitVec.slice
            __opcode
            15
            1)
        let Rv :=
          (BitVec.slice
            __opcode
            13
            2)
        let i4l :=
          (BitVec.slice
            __opcode
            10
            3)
        let Zn :=
          (BitVec.slice
            __opcode
            5
            5)
        let U :=
          (BitVec.slice
            __opcode
            4
            1)
        let S :=
          (BitVec.slice
            __opcode
            3
            1)
        let off2 :=
          (BitVec.slice
            __opcode
            0
            2)
        (decode_UMLALL_ZA_ZZi_S
          Zm
          i4h
          Rv
          i4l
          Zn
          U
          S
          off2)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC10#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 4 2)) == (0b110#3 : (BitVec 3)))) : Bool) : Bool), 2583, (do
        let Zm :=
          (BitVec.slice
            __opcode
            16
            4)
        let i4h :=
          (BitVec.slice
            __opcode
            15
            1)
        let Rv :=
          (BitVec.slice
            __opcode
            13
            2)
        let i4l :=
          (BitVec.slice
            __opcode
            10
            3)
        let Zn :=
          (BitVec.slice
            __opcode
            5
            5)
        let U :=
          (BitVec.slice
            __opcode
            4
            1)
        let S :=
          (BitVec.slice
            __opcode
            3
            1)
        let off2 :=
          (BitVec.slice
            __opcode
            0
            2)
        (decode_UMLSLL_ZA_ZZi_S
          Zm
          i4h
          Rv
          i4l
          Zn
          U
          S
          off2)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC10#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 4 2)) == (0b000#3 : (BitVec 3)))) : Bool) : Bool), 2584, (do
        let Zm :=
          (BitVec.slice
            __opcode
            16
            4)
        let i4h :=
          (BitVec.slice
            __opcode
            15
            1)
        let Rv :=
          (BitVec.slice
            __opcode
            13
            2)
        let i4l :=
          (BitVec.slice
            __opcode
            10
            3)
        let Zn :=
          (BitVec.slice
            __opcode
            5
            5)
        let U :=
          (BitVec.slice
            __opcode
            4
            1)
        let S :=
          (BitVec.slice
            __opcode
            3
            1)
        let off2 :=
          (BitVec.slice
            __opcode
            0
            2)
        (decode_SMLALL_ZA_ZZi_S
          Zm
          i4h
          Rv
          i4l
          Zn
          U
          S
          off2)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC10#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 4 2)) == (0b010#3 : (BitVec 3)))) : Bool) : Bool), 2585, (do
        let Zm :=
          (BitVec.slice
            __opcode
            16
            4)
        let i4h :=
          (BitVec.slice
            __opcode
            15
            1)
        let Rv :=
          (BitVec.slice
            __opcode
            13
            2)
        let i4l :=
          (BitVec.slice
            __opcode
            10
            3)
        let Zn :=
          (BitVec.slice
            __opcode
            5
            5)
        let U :=
          (BitVec.slice
            __opcode
            4
            1)
        let S :=
          (BitVec.slice
            __opcode
            3
            1)
        let off2 :=
          (BitVec.slice
            __opcode
            0
            2)
        (decode_SMLSLL_ZA_ZZi_S
          Zm
          i4h
          Rv
          i4l
          Zn
          U
          S
          off2)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC10#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 4 2)) == (0b001#3 : (BitVec 3)))) : Bool) : Bool), 2586, (do
        let Zm :=
          (BitVec.slice
            __opcode
            16
            4)
        let i4h :=
          (BitVec.slice
            __opcode
            15
            1)
        let Rv :=
          (BitVec.slice
            __opcode
            13
            2)
        let i4l :=
          (BitVec.slice
            __opcode
            10
            3)
        let Zn :=
          (BitVec.slice
            __opcode
            5
            5)
        let U :=
          (BitVec.slice
            __opcode
            4
            1)
        let S :=
          (BitVec.slice
            __opcode
            3
            1)
        let off2 :=
          (BitVec.slice
            __opcode
            0
            2)
        (decode_USMLALL_ZA_ZZi_S
          Zm
          i4h
          Rv
          i4l
          Zn
          U
          S
          off2)
        (pure false))⟩ ]

end
end IsaWitness.Std.Cycle.RegistryV2.Model
