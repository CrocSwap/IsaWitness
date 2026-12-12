/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Site
public import ArmFull.Fn.M1081

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.exception

def sMESeg12Sites (__opcode : BitVec 32) : List (Site Bool) := [
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11000001111#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 16 15)) == (0b00#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b010#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 5 2)) == (0x6#4 : (BitVec 4)))))) : Bool) : Bool), 2617, (do
        let Zm := (BitVec.slice __opcode 17 4)
        let Rv := (BitVec.slice __opcode 13 2)
        let Zn := (BitVec.slice __opcode 6 4)
        let U := (BitVec.slice __opcode 4 1)
        let S := (BitVec.slice __opcode 3 1)
        let off2 := (BitVec.slice __opcode 0 2)
        (decode_UMLSL_ZA_ZZW_2x2 Zm Rv Zn U S off2)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11000001111#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 16 15)) == (0b00#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b010#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 5 2)) == (0x0#4 : (BitVec 4)))))) : Bool) : Bool), 2618, (do
        let Zm := (BitVec.slice __opcode 17 4)
        let Rv := (BitVec.slice __opcode 13 2)
        let Zn := (BitVec.slice __opcode 6 4)
        let U := (BitVec.slice __opcode 4 1)
        let S := (BitVec.slice __opcode 3 1)
        let off2 := (BitVec.slice __opcode 0 2)
        (decode_SMLAL_ZA_ZZW_2x2 Zm Rv Zn U S off2)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11000001111#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 16 15)) == (0b00#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b010#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 5 2)) == (0x2#4 : (BitVec 4)))))) : Bool) : Bool), 2619, (do
        let Zm := (BitVec.slice __opcode 17 4)
        let Rv := (BitVec.slice __opcode 13 2)
        let Zn := (BitVec.slice __opcode 6 4)
        let U := (BitVec.slice __opcode 4 1)
        let S := (BitVec.slice __opcode 3 1)
        let off2 := (BitVec.slice __opcode 0 2)
        (decode_SMLSL_ZA_ZZW_2x2 Zm Rv Zn U S off2)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC16#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b010#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 4 2)) == (0b100#3 : (BitVec 3)))))) : Bool) : Bool), 2620, (do
        let Zm := (BitVec.slice __opcode 16 4)
        let Rv := (BitVec.slice __opcode 13 2)
        let Zn := (BitVec.slice __opcode 5 5)
        let U := (BitVec.slice __opcode 4 1)
        let S := (BitVec.slice __opcode 3 1)
        let off2 := (BitVec.slice __opcode 0 2)
        (decode_UMLAL_ZA_ZZV_2x1 Zm Rv Zn U S off2)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC16#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b010#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 4 2)) == (0b110#3 : (BitVec 3)))))) : Bool) : Bool), 2621, (do
        let Zm := (BitVec.slice __opcode 16 4)
        let Rv := (BitVec.slice __opcode 13 2)
        let Zn := (BitVec.slice __opcode 5 5)
        let U := (BitVec.slice __opcode 4 1)
        let S := (BitVec.slice __opcode 3 1)
        let off2 := (BitVec.slice __opcode 0 2)
        (decode_UMLSL_ZA_ZZV_2x1 Zm Rv Zn U S off2)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC16#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b010#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 4 2)) == (0b000#3 : (BitVec 3)))))) : Bool) : Bool), 2622, (do
        let Zm := (BitVec.slice __opcode 16 4)
        let Rv := (BitVec.slice __opcode 13 2)
        let Zn := (BitVec.slice __opcode 5 5)
        let U := (BitVec.slice __opcode 4 1)
        let S := (BitVec.slice __opcode 3 1)
        let off2 := (BitVec.slice __opcode 0 2)
        (decode_SMLAL_ZA_ZZV_2x1 Zm Rv Zn U S off2)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC16#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b010#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 4 2)) == (0b010#3 : (BitVec 3)))))) : Bool) : Bool), 2623, (do
        let Zm := (BitVec.slice __opcode 16 4)
        let Rv := (BitVec.slice __opcode 13 2)
        let Zn := (BitVec.slice __opcode 5 5)
        let U := (BitVec.slice __opcode 4 1)
        let S := (BitVec.slice __opcode 3 1)
        let off2 := (BitVec.slice __opcode 0 2)
        (decode_SMLSL_ZA_ZZV_2x1 Zm Rv Zn U S off2)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11000001111#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 17 15)) == (0b010#3 : (BitVec 3))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b010#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 5) (Sail.BitVec.extractLsb __opcode 6 2)) == (0b00100#5 : (BitVec 5)))))) : Bool) : Bool), 2624, (do
        let Zm := (BitVec.slice __opcode 18 3)
        let Rv := (BitVec.slice __opcode 13 2)
        let Zn := (BitVec.slice __opcode 7 3)
        let U := (BitVec.slice __opcode 4 1)
        let S := (BitVec.slice __opcode 3 1)
        let off2 := (BitVec.slice __opcode 0 2)
        (decode_UMLAL_ZA_ZZW_4x4 Zm Rv Zn U S off2)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11000001111#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 17 15)) == (0b010#3 : (BitVec 3))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b010#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 5) (Sail.BitVec.extractLsb __opcode 6 2)) == (0b00110#5 : (BitVec 5)))))) : Bool) : Bool), 2625, (do
        let Zm := (BitVec.slice __opcode 18 3)
        let Rv := (BitVec.slice __opcode 13 2)
        let Zn := (BitVec.slice __opcode 7 3)
        let U := (BitVec.slice __opcode 4 1)
        let S := (BitVec.slice __opcode 3 1)
        let off2 := (BitVec.slice __opcode 0 2)
        (decode_UMLSL_ZA_ZZW_4x4 Zm Rv Zn U S off2)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11000001111#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 17 15)) == (0b010#3 : (BitVec 3))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b010#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 5) (Sail.BitVec.extractLsb __opcode 6 2)) == (0b00000#5 : (BitVec 5)))))) : Bool) : Bool), 2626, (do
        let Zm := (BitVec.slice __opcode 18 3)
        let Rv := (BitVec.slice __opcode 13 2)
        let Zn := (BitVec.slice __opcode 7 3)
        let U := (BitVec.slice __opcode 4 1)
        let S := (BitVec.slice __opcode 3 1)
        let off2 := (BitVec.slice __opcode 0 2)
        (decode_SMLAL_ZA_ZZW_4x4 Zm Rv Zn U S off2)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11000001111#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 17 15)) == (0b010#3 : (BitVec 3))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b010#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 5) (Sail.BitVec.extractLsb __opcode 6 2)) == (0b00010#5 : (BitVec 5)))))) : Bool) : Bool), 2627, (do
        let Zm := (BitVec.slice __opcode 18 3)
        let Rv := (BitVec.slice __opcode 13 2)
        let Zn := (BitVec.slice __opcode 7 3)
        let U := (BitVec.slice __opcode 4 1)
        let S := (BitVec.slice __opcode 3 1)
        let off2 := (BitVec.slice __opcode 0 2)
        (decode_SMLSL_ZA_ZZW_4x4 Zm Rv Zn U S off2)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC17#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b010#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 4 2)) == (0b100#3 : (BitVec 3)))))) : Bool) : Bool), 2628, (do
        let Zm := (BitVec.slice __opcode 16 4)
        let Rv := (BitVec.slice __opcode 13 2)
        let Zn := (BitVec.slice __opcode 5 5)
        let U := (BitVec.slice __opcode 4 1)
        let S := (BitVec.slice __opcode 3 1)
        let off2 := (BitVec.slice __opcode 0 2)
        (decode_UMLAL_ZA_ZZV_4x1 Zm Rv Zn U S off2)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC17#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b010#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 4 2)) == (0b110#3 : (BitVec 3)))))) : Bool) : Bool), 2629, (do
        let Zm := (BitVec.slice __opcode 16 4)
        let Rv := (BitVec.slice __opcode 13 2)
        let Zn := (BitVec.slice __opcode 5 5)
        let U := (BitVec.slice __opcode 4 1)
        let S := (BitVec.slice __opcode 3 1)
        let off2 := (BitVec.slice __opcode 0 2)
        (decode_UMLSL_ZA_ZZV_4x1 Zm Rv Zn U S off2)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC17#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b010#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 4 2)) == (0b000#3 : (BitVec 3)))))) : Bool) : Bool), 2630, (do
        let Zm := (BitVec.slice __opcode 16 4)
        let Rv := (BitVec.slice __opcode 13 2)
        let Zn := (BitVec.slice __opcode 5 5)
        let U := (BitVec.slice __opcode 4 1)
        let S := (BitVec.slice __opcode 3 1)
        let off2 := (BitVec.slice __opcode 0 2)
        (decode_SMLAL_ZA_ZZV_4x1 Zm Rv Zn U S off2)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC17#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b010#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 4 2)) == (0b010#3 : (BitVec 3)))))) : Bool) : Bool), 2631, (do
        let Zm := (BitVec.slice __opcode 16 4)
        let Rv := (BitVec.slice __opcode 13 2)
        let Zn := (BitVec.slice __opcode 5 5)
        let U := (BitVec.slice __opcode 4 1)
        let S := (BitVec.slice __opcode 3 1)
        let off2 :=
          (BitVec.slice __opcode 0 2)
        (decode_SMLSL_ZA_ZZV_4x1 Zm Rv Zn U S
          off2)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC1C#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 12 12)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 4 3)) == (0b10#2 : (BitVec 2))))) : Bool) : Bool), 2632, (do
        let Zm :=
          (BitVec.slice __opcode 16 4)
        let i3h :=
          (BitVec.slice __opcode 15 1)
        let Rv :=
          (BitVec.slice __opcode 13 2)
        let i3l :=
          (BitVec.slice __opcode 10 2)
        let Zn :=
          (BitVec.slice __opcode 5 5)
        let U :=
          (BitVec.slice __opcode 4 1)
        let S :=
          (BitVec.slice __opcode 3 1)
        let off3 :=
          (BitVec.slice __opcode 0 3)
        (decode_UMLAL_ZA_ZZi_1 Zm i3h Rv
          i3l Zn U S off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC1C#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 12 12)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 4 3)) == (0b11#2 : (BitVec 2))))) : Bool) : Bool), 2633, (do
        let Zm :=
          (BitVec.slice __opcode 16 4)
        let i3h :=
          (BitVec.slice __opcode 15 1)
        let Rv :=
          (BitVec.slice __opcode 13 2)
        let i3l :=
          (BitVec.slice __opcode 10 2)
        let Zn :=
          (BitVec.slice __opcode 5 5)
        let U :=
          (BitVec.slice __opcode 4 1)
        let S :=
          (BitVec.slice __opcode 3 1)
        let off3 :=
          (BitVec.slice __opcode 0 3)
        (decode_UMLSL_ZA_ZZi_1 Zm i3h
          Rv i3l Zn U S off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC1C#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 12 12)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 4 3)) == (0b00#2 : (BitVec 2))))) : Bool) : Bool), 2634, (do
        let Zm :=
          (BitVec.slice __opcode
            16 4)
        let i3h :=
          (BitVec.slice __opcode
            15 1)
        let Rv :=
          (BitVec.slice __opcode
            13 2)
        let i3l :=
          (BitVec.slice __opcode
            10 2)
        let Zn :=
          (BitVec.slice __opcode 5
            5)
        let U :=
          (BitVec.slice __opcode 4
            1)
        let S :=
          (BitVec.slice __opcode 3
            1)
        let off3 :=
          (BitVec.slice __opcode 0
            3)
        (decode_SMLAL_ZA_ZZi_1 Zm
          i3h Rv i3l Zn U S off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC1C#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 12 12)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 4 3)) == (0b01#2 : (BitVec 2))))) : Bool) : Bool), 2635, (do
        let Zm :=
          (BitVec.slice
            __opcode 16 4)
        let i3h :=
          (BitVec.slice
            __opcode 15 1)
        let Rv :=
          (BitVec.slice
            __opcode 13 2)
        let i3l :=
          (BitVec.slice
            __opcode 10 2)
        let Zn :=
          (BitVec.slice
            __opcode 5 5)
        let U :=
          (BitVec.slice
            __opcode 4 1)
        let S :=
          (BitVec.slice
            __opcode 3 1)
        let off3 :=
          (BitVec.slice
            __opcode 0 3)
        (decode_SMLSL_ZA_ZZi_1
          Zm i3h Rv i3l Zn U S
          off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC1D#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 12 12)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 5 3)) == (0b010#3 : (BitVec 3)))))) : Bool) : Bool), 2636, (do
        let Zm :=
          (BitVec.slice
            __opcode 16 4)
        let Rv :=
          (BitVec.slice
            __opcode 13 2)
        let i3h :=
          (BitVec.slice
            __opcode 10 2)
        let Zn :=
          (BitVec.slice
            __opcode 6 4)
        let U :=
          (BitVec.slice
            __opcode 4 1)
        let S :=
          (BitVec.slice
            __opcode 3 1)
        let i3l :=
          (BitVec.slice
            __opcode 2 1)
        let off2 :=
          (BitVec.slice
            __opcode 0 2)
        (decode_UMLAL_ZA_ZZi_2xi
          Zm Rv i3h Zn U S
          i3l off2)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC1D#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 12 12)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 5 3)) == (0b011#3 : (BitVec 3)))))) : Bool) : Bool), 2637, (do
        let Zm :=
          (BitVec.slice
            __opcode
            16 4)
        let Rv :=
          (BitVec.slice
            __opcode
            13 2)
        let i3h :=
          (BitVec.slice
            __opcode
            10 2)
        let Zn :=
          (BitVec.slice
            __opcode 6
            4)
        let U :=
          (BitVec.slice
            __opcode 4
            1)
        let S :=
          (BitVec.slice
            __opcode 3
            1)
        let i3l :=
          (BitVec.slice
            __opcode 2
            1)
        let off2 :=
          (BitVec.slice
            __opcode 0
            2)
        (decode_UMLSL_ZA_ZZi_2xi
          Zm Rv i3h Zn
          U S i3l off2)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC1D#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 12 12)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 5 3)) == (0b000#3 : (BitVec 3)))))) : Bool) : Bool), 2638, (do
        let Zm :=
          (BitVec.slice
            __opcode
            16 4)
        let Rv :=
          (BitVec.slice
            __opcode
            13 2)
        let i3h :=
          (BitVec.slice
            __opcode
            10 2)
        let Zn :=
          (BitVec.slice
            __opcode
            6 4)
        let U :=
          (BitVec.slice
            __opcode
            4 1)
        let S :=
          (BitVec.slice
            __opcode
            3 1)
        let i3l :=
          (BitVec.slice
            __opcode
            2 1)
        let off2 :=
          (BitVec.slice
            __opcode
            0 2)
        (decode_SMLAL_ZA_ZZi_2xi
          Zm Rv
          i3h Zn U
          S i3l
          off2)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC1D#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 12 12)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 5 3)) == (0b001#3 : (BitVec 3)))))) : Bool) : Bool), 2639, (do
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
        let i3h :=
          (BitVec.slice
            __opcode
            10
            2)
        let Zn :=
          (BitVec.slice
            __opcode
            6
            4)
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
        let i3l :=
          (BitVec.slice
            __opcode
            2
            1)
        let off2 :=
          (BitVec.slice
            __opcode
            0
            2)
        (decode_SMLSL_ZA_ZZi_2xi
          Zm
          Rv
          i3h
          Zn U
          S
          i3l
          off2)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC1D#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 12 12)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 6 3)) == (0x2#4 : (BitVec 4)))))) : Bool) : Bool), 2640, (do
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
        let i3h :=
          (BitVec.slice
            __opcode
            10
            2)
        let Zn :=
          (BitVec.slice
            __opcode
            7
            3)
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
        let i3l :=
          (BitVec.slice
            __opcode
            2
            1)
        let off2 :=
          (BitVec.slice
            __opcode
            0
            2)
        (decode_UMLAL_ZA_ZZi_4xi
          Zm
          Rv
          i3h
          Zn
          U
          S
          i3l
          off2)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC1D#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 12 12)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 6 3)) == (0x3#4 : (BitVec 4)))))) : Bool) : Bool), 2641, (do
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
        let i3h :=
          (BitVec.slice
            __opcode
            10
            2)
        let Zn :=
          (BitVec.slice
            __opcode
            7
            3)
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
        let i3l :=
          (BitVec.slice
            __opcode
            2
            1)
        let off2 :=
          (BitVec.slice
            __opcode
            0
            2)
        (decode_UMLSL_ZA_ZZi_4xi
          Zm
          Rv
          i3h
          Zn
          U
          S
          i3l
          off2)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC1D#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 12 12)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 6 3)) == (0x0#4 : (BitVec 4)))))) : Bool) : Bool), 2642, (do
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
        let i3h :=
          (BitVec.slice
            __opcode
            10
            2)
        let Zn :=
          (BitVec.slice
            __opcode
            7
            3)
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
        let i3l :=
          (BitVec.slice
            __opcode
            2
            1)
        let off2 :=
          (BitVec.slice
            __opcode
            0
            2)
        (decode_SMLAL_ZA_ZZi_4xi
          Zm
          Rv
          i3h
          Zn
          U
          S
          i3l
          off2)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC1D#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 12 12)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 6 3)) == (0x1#4 : (BitVec 4)))))) : Bool) : Bool), 2643, (do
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
        let i3h :=
          (BitVec.slice
            __opcode
            10
            2)
        let Zn :=
          (BitVec.slice
            __opcode
            7
            3)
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
        let i3l :=
          (BitVec.slice
            __opcode
            2
            1)
        let off2 :=
          (BitVec.slice
            __opcode
            0
            2)
        (decode_SMLSL_ZA_ZZi_4xi
          Zm
          Rv
          i3h
          Zn
          U
          S
          i3l
          off2)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0xC1#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 16 5)) == (0x580#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (1#1 : (BitVec 1)))))) : Bool) : Bool), 2644, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let Zm :=
          (BitVec.slice
            __opcode
            17
            4)
        let Zdn :=
          (BitVec.slice
            __opcode
            1
            4)
        let U :=
          (BitVec.slice
            __opcode
            0
            1)
        (decode_UMAX_MZ_ZZW_2x2
          size
          Zm
          Zdn
          U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0xC1#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 16 5)) == (0x580#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (0#1 : (BitVec 1)))))) : Bool) : Bool), 2645, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let Zm :=
          (BitVec.slice
            __opcode
            17
            4)
        let Zdn :=
          (BitVec.slice
            __opcode
            1
            4)
        let U :=
          (BitVec.slice
            __opcode
            0
            1)
        (decode_SMAX_MZ_ZZW_2x2
          size
          Zm
          Zdn
          U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0xC1#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 21 20)) == (0b10#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 15 5)) == (0b10100000000#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (1#1 : (BitVec 1)))))) : Bool) : Bool), 2646, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let Zm :=
          (BitVec.slice
            __opcode
            16
            4)
        let Zdn :=
          (BitVec.slice
            __opcode
            1
            4)
        let U :=
          (BitVec.slice
            __opcode
            0
            1)
        (decode_UMAX_MZ_ZZV_2x1
          size
          Zm
          Zdn
          U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0xC1#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 21 20)) == (0b10#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 15 5)) == (0b10100000000#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (0#1 : (BitVec 1)))))) : Bool) : Bool), 2647, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let Zm :=
          (BitVec.slice
            __opcode
            16
            4)
        let Zdn :=
          (BitVec.slice
            __opcode
            1
            4)
        let U :=
          (BitVec.slice
            __opcode
            0
            1)
        (decode_SMAX_MZ_ZZV_2x1
          size
          Zm
          Zdn
          U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0xC1#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 13) (Sail.BitVec.extractLsb __opcode 17 5)) == (0b0010111000000#13 : (BitVec 13))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b01#2 : (BitVec 2)))))) : Bool) : Bool), 2648, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let Zm :=
          (BitVec.slice
            __opcode
            18
            3)
        let Zdn :=
          (BitVec.slice
            __opcode
            2
            3)
        let U :=
          (BitVec.slice
            __opcode
            0
            1)
        (decode_UMAX_MZ_ZZW_4x4
          size
          Zm
          Zdn
          U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0xC1#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 13) (Sail.BitVec.extractLsb __opcode 17 5)) == (0b0010111000000#13 : (BitVec 13))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b00#2 : (BitVec 2)))))) : Bool) : Bool), 2649, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let Zm :=
          (BitVec.slice
            __opcode
            18
            3)
        let Zdn :=
          (BitVec.slice
            __opcode
            2
            3)
        let U :=
          (BitVec.slice
            __opcode
            0
            1)
        (decode_SMAX_MZ_ZZW_4x4
          size
          Zm
          Zdn
          U)
        (pure false))⟩ ]

end
end IsaWitness.Std.Cycle.RegistryV2.Model
