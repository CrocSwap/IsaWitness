/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Site
public import ArmFull.Fn.M1080

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.exception

def sMESeg11Sites (__opcode : BitVec 32) : List (Site Bool) := [
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC10#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 4 2)) == (0b101#3 : (BitVec 3)))) : Bool) : Bool), 2587, (do
        let Zm := (BitVec.slice __opcode 16 4)
        let i4h := (BitVec.slice __opcode 15 1)
        let Rv := (BitVec.slice __opcode 13 2)
        let i4l := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let U := (BitVec.slice __opcode 4 1)
        let S := (BitVec.slice __opcode 3 1)
        let off2 := (BitVec.slice __opcode 0 2)
        (decode_SUMLALL_ZA_ZZi_S Zm i4h Rv i4l Zn U S off2)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC18#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 12 12)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 4 2)) == (0b100#3 : (BitVec 3))))) : Bool) : Bool), 2588, (do
        let Zm := (BitVec.slice __opcode 16 4)
        let i3h := (BitVec.slice __opcode 15 1)
        let Rv := (BitVec.slice __opcode 13 2)
        let i3l := (BitVec.slice __opcode 10 2)
        let Zn := (BitVec.slice __opcode 5 5)
        let U := (BitVec.slice __opcode 4 1)
        let S := (BitVec.slice __opcode 3 1)
        let off2 := (BitVec.slice __opcode 0 2)
        (decode_UMLALL_ZA_ZZi_D Zm i3h Rv i3l Zn U S off2)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC18#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 12 12)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 4 2)) == (0b110#3 : (BitVec 3))))) : Bool) : Bool), 2589, (do
        let Zm := (BitVec.slice __opcode 16 4)
        let i3h := (BitVec.slice __opcode 15 1)
        let Rv := (BitVec.slice __opcode 13 2)
        let i3l := (BitVec.slice __opcode 10 2)
        let Zn := (BitVec.slice __opcode 5 5)
        let U := (BitVec.slice __opcode 4 1)
        let S := (BitVec.slice __opcode 3 1)
        let off2 := (BitVec.slice __opcode 0 2)
        (decode_UMLSLL_ZA_ZZi_D Zm i3h Rv i3l Zn U S off2)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC18#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 12 12)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 4 2)) == (0b000#3 : (BitVec 3))))) : Bool) : Bool), 2590, (do
        let Zm := (BitVec.slice __opcode 16 4)
        let i3h := (BitVec.slice __opcode 15 1)
        let Rv := (BitVec.slice __opcode 13 2)
        let i3l := (BitVec.slice __opcode 10 2)
        let Zn := (BitVec.slice __opcode 5 5)
        let U := (BitVec.slice __opcode 4 1)
        let S := (BitVec.slice __opcode 3 1)
        let off2 := (BitVec.slice __opcode 0 2)
        (decode_SMLALL_ZA_ZZi_D Zm i3h Rv i3l Zn U S off2)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC18#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 12 12)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 4 2)) == (0b010#3 : (BitVec 3))))) : Bool) : Bool), 2591, (do
        let Zm := (BitVec.slice __opcode 16 4)
        let i3h := (BitVec.slice __opcode 15 1)
        let Rv := (BitVec.slice __opcode 13 2)
        let i3l := (BitVec.slice __opcode 10 2)
        let Zn := (BitVec.slice __opcode 5 5)
        let U := (BitVec.slice __opcode 4 1)
        let S := (BitVec.slice __opcode 3 1)
        let off2 := (BitVec.slice __opcode 0 2)
        (decode_SMLSLL_ZA_ZZi_D Zm i3h Rv i3l Zn U S off2)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC11#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 12 12)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 5 3)) == (0b010#3 : (BitVec 3)))))) : Bool) : Bool), 2592, (do
        let Zm := (BitVec.slice __opcode 16 4)
        let Rv := (BitVec.slice __opcode 13 2)
        let i4h := (BitVec.slice __opcode 10 2)
        let Zn := (BitVec.slice __opcode 6 4)
        let U := (BitVec.slice __opcode 4 1)
        let S := (BitVec.slice __opcode 3 1)
        let i4l := (BitVec.slice __opcode 1 2)
        let o1 := (BitVec.slice __opcode 0 1)
        (decode_UMLALL_ZA_ZZi_S2xi Zm Rv i4h Zn U S i4l o1)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC11#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 12 12)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 5 3)) == (0b011#3 : (BitVec 3)))))) : Bool) : Bool), 2593, (do
        let Zm := (BitVec.slice __opcode 16 4)
        let Rv := (BitVec.slice __opcode 13 2)
        let i4h := (BitVec.slice __opcode 10 2)
        let Zn := (BitVec.slice __opcode 6 4)
        let U := (BitVec.slice __opcode 4 1)
        let S := (BitVec.slice __opcode 3 1)
        let i4l := (BitVec.slice __opcode 1 2)
        let o1 := (BitVec.slice __opcode 0 1)
        (decode_UMLSLL_ZA_ZZi_S2xi Zm Rv i4h Zn U S i4l o1)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC11#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 12 12)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 5 3)) == (0b000#3 : (BitVec 3)))))) : Bool) : Bool), 2594, (do
        let Zm := (BitVec.slice __opcode 16 4)
        let Rv := (BitVec.slice __opcode 13 2)
        let i4h := (BitVec.slice __opcode 10 2)
        let Zn := (BitVec.slice __opcode 6 4)
        let U := (BitVec.slice __opcode 4 1)
        let S := (BitVec.slice __opcode 3 1)
        let i4l := (BitVec.slice __opcode 1 2)
        let o1 := (BitVec.slice __opcode 0 1)
        (decode_SMLALL_ZA_ZZi_S2xi Zm Rv i4h Zn U S i4l o1)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC11#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 12 12)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 5 3)) == (0b001#3 : (BitVec 3)))))) : Bool) : Bool), 2595, (do
        let Zm := (BitVec.slice __opcode 16 4)
        let Rv := (BitVec.slice __opcode 13 2)
        let i4h := (BitVec.slice __opcode 10 2)
        let Zn := (BitVec.slice __opcode 6 4)
        let U := (BitVec.slice __opcode 4 1)
        let S := (BitVec.slice __opcode 3 1)
        let i4l := (BitVec.slice __opcode 1 2)
        let o1 := (BitVec.slice __opcode 0 1)
        (decode_SMLSLL_ZA_ZZi_S2xi Zm Rv i4h Zn U S i4l o1)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC11#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 12 12)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 5 3)) == (0b100#3 : (BitVec 3)))))) : Bool) : Bool), 2596, (do
        let Zm := (BitVec.slice __opcode 16 4)
        let Rv := (BitVec.slice __opcode 13 2)
        let i4h := (BitVec.slice __opcode 10 2)
        let Zn := (BitVec.slice __opcode 6 4)
        let U := (BitVec.slice __opcode 4 1)
        let S := (BitVec.slice __opcode 3 1)
        let i4l := (BitVec.slice __opcode 1 2)
        let o1 := (BitVec.slice __opcode 0 1)
        (decode_USMLALL_ZA_ZZi_S2xi Zm Rv i4h Zn U S i4l o1)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC11#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 12 12)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 5 3)) == (0b110#3 : (BitVec 3)))))) : Bool) : Bool), 2597, (do
        let Zm := (BitVec.slice __opcode 16 4)
        let Rv := (BitVec.slice __opcode 13 2)
        let i4h := (BitVec.slice __opcode 10 2)
        let Zn := (BitVec.slice __opcode 6 4)
        let U := (BitVec.slice __opcode 4 1)
        let S := (BitVec.slice __opcode 3 1)
        let i4l := (BitVec.slice __opcode 1 2)
        let o1 := (BitVec.slice __opcode 0 1)
        (decode_SUMLALL_ZA_ZZi_S2xi Zm Rv i4h Zn U S i4l o1)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC19#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 12 11)) == (0b00#2 : (BitVec 2))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 5 3)) == (0b010#3 : (BitVec 3)))))) : Bool) : Bool), 2598, (do
        let Zm := (BitVec.slice __opcode 16 4)
        let Rv := (BitVec.slice __opcode 13 2)
        let i3h := (BitVec.slice __opcode 10 1)
        let Zn := (BitVec.slice __opcode 6 4)
        let U := (BitVec.slice __opcode 4 1)
        let S := (BitVec.slice __opcode 3 1)
        let i3l := (BitVec.slice __opcode 1 2)
        let o1 := (BitVec.slice __opcode 0 1)
        (decode_UMLALL_ZA_ZZi_D2xi Zm Rv i3h Zn U S i3l o1)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC19#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 12 11)) == (0b00#2 : (BitVec 2))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 5 3)) == (0b011#3 : (BitVec 3)))))) : Bool) : Bool), 2599, (do
        let Zm := (BitVec.slice __opcode 16 4)
        let Rv := (BitVec.slice __opcode 13 2)
        let i3h := (BitVec.slice __opcode 10 1)
        let Zn := (BitVec.slice __opcode 6 4)
        let U := (BitVec.slice __opcode 4 1)
        let S := (BitVec.slice __opcode 3 1)
        let i3l := (BitVec.slice __opcode 1 2)
        let o1 := (BitVec.slice __opcode 0 1)
        (decode_UMLSLL_ZA_ZZi_D2xi Zm Rv i3h Zn U S
          i3l o1)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC19#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 12 11)) == (0b00#2 : (BitVec 2))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 5 3)) == (0b000#3 : (BitVec 3)))))) : Bool) : Bool), 2600, (do
        let Zm := (BitVec.slice __opcode 16 4)
        let Rv := (BitVec.slice __opcode 13 2)
        let i3h := (BitVec.slice __opcode 10 1)
        let Zn := (BitVec.slice __opcode 6 4)
        let U := (BitVec.slice __opcode 4 1)
        let S := (BitVec.slice __opcode 3 1)
        let i3l := (BitVec.slice __opcode 1 2)
        let o1 := (BitVec.slice __opcode 0 1)
        (decode_SMLALL_ZA_ZZi_D2xi Zm Rv i3h Zn U
          S i3l o1)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC19#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 12 11)) == (0b00#2 : (BitVec 2))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 5 3)) == (0b001#3 : (BitVec 3)))))) : Bool) : Bool), 2601, (do
        let Zm := (BitVec.slice __opcode 16 4)
        let Rv := (BitVec.slice __opcode 13 2)
        let i3h :=
          (BitVec.slice __opcode 10 1)
        let Zn := (BitVec.slice __opcode 6 4)
        let U := (BitVec.slice __opcode 4 1)
        let S := (BitVec.slice __opcode 3 1)
        let i3l := (BitVec.slice __opcode 1 2)
        let o1 := (BitVec.slice __opcode 0 1)
        (decode_SMLSLL_ZA_ZZi_D2xi Zm Rv i3h
          Zn U S i3l o1)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC11#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 12 12)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 6 3)) == (0x2#4 : (BitVec 4)))))) : Bool) : Bool), 2602, (do
        let Zm :=
          (BitVec.slice __opcode 16 4)
        let Rv :=
          (BitVec.slice __opcode 13 2)
        let i4h :=
          (BitVec.slice __opcode 10 2)
        let Zn :=
          (BitVec.slice __opcode 7 3)
        let U :=
          (BitVec.slice __opcode 4 1)
        let S :=
          (BitVec.slice __opcode 3 1)
        let i4l :=
          (BitVec.slice __opcode 1 2)
        let o1 :=
          (BitVec.slice __opcode 0 1)
        (decode_UMLALL_ZA_ZZi_S4xi Zm Rv
          i4h Zn U S i4l o1)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC11#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 12 12)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 6 3)) == (0x3#4 : (BitVec 4)))))) : Bool) : Bool), 2603, (do
        let Zm :=
          (BitVec.slice __opcode 16 4)
        let Rv :=
          (BitVec.slice __opcode 13 2)
        let i4h :=
          (BitVec.slice __opcode 10 2)
        let Zn :=
          (BitVec.slice __opcode 7 3)
        let U :=
          (BitVec.slice __opcode 4 1)
        let S :=
          (BitVec.slice __opcode 3 1)
        let i4l :=
          (BitVec.slice __opcode 1 2)
        let o1 :=
          (BitVec.slice __opcode 0 1)
        (decode_UMLSLL_ZA_ZZi_S4xi Zm
          Rv i4h Zn U S i4l o1)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC11#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 12 12)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 6 3)) == (0x0#4 : (BitVec 4)))))) : Bool) : Bool), 2604, (do
        let Zm :=
          (BitVec.slice __opcode
            16 4)
        let Rv :=
          (BitVec.slice __opcode
            13 2)
        let i4h :=
          (BitVec.slice __opcode
            10 2)
        let Zn :=
          (BitVec.slice __opcode 7
            3)
        let U :=
          (BitVec.slice __opcode 4
            1)
        let S :=
          (BitVec.slice __opcode 3
            1)
        let i4l :=
          (BitVec.slice __opcode 1
            2)
        let o1 :=
          (BitVec.slice __opcode 0
            1)
        (decode_SMLALL_ZA_ZZi_S4xi
          Zm Rv i4h Zn U S i4l o1)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC11#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 12 12)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 6 3)) == (0x1#4 : (BitVec 4)))))) : Bool) : Bool), 2605, (do
        let Zm :=
          (BitVec.slice
            __opcode 16 4)
        let Rv :=
          (BitVec.slice
            __opcode 13 2)
        let i4h :=
          (BitVec.slice
            __opcode 10 2)
        let Zn :=
          (BitVec.slice
            __opcode 7 3)
        let U :=
          (BitVec.slice
            __opcode 4 1)
        let S :=
          (BitVec.slice
            __opcode 3 1)
        let i4l :=
          (BitVec.slice
            __opcode 1 2)
        let o1 :=
          (BitVec.slice
            __opcode 0 1)
        (decode_SMLSLL_ZA_ZZi_S4xi
          Zm Rv i4h Zn U S i4l
          o1)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC11#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 12 12)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 6 3)) == (0x4#4 : (BitVec 4)))))) : Bool) : Bool), 2606, (do
        let Zm :=
          (BitVec.slice
            __opcode 16 4)
        let Rv :=
          (BitVec.slice
            __opcode 13 2)
        let i4h :=
          (BitVec.slice
            __opcode 10 2)
        let Zn :=
          (BitVec.slice
            __opcode 7 3)
        let U :=
          (BitVec.slice
            __opcode 4 1)
        let S :=
          (BitVec.slice
            __opcode 3 1)
        let i4l :=
          (BitVec.slice
            __opcode 1 2)
        let o1 :=
          (BitVec.slice
            __opcode 0 1)
        (decode_USMLALL_ZA_ZZi_S4xi
          Zm Rv i4h Zn U S
          i4l o1)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC11#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 12 12)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 6 3)) == (0x6#4 : (BitVec 4)))))) : Bool) : Bool), 2607, (do
        let Zm :=
          (BitVec.slice
            __opcode
            16 4)
        let Rv :=
          (BitVec.slice
            __opcode
            13 2)
        let i4h :=
          (BitVec.slice
            __opcode
            10 2)
        let Zn :=
          (BitVec.slice
            __opcode 7
            3)
        let U :=
          (BitVec.slice
            __opcode 4
            1)
        let S :=
          (BitVec.slice
            __opcode 3
            1)
        let i4l :=
          (BitVec.slice
            __opcode 1
            2)
        let o1 :=
          (BitVec.slice
            __opcode 0
            1)
        (decode_SUMLALL_ZA_ZZi_S4xi
          Zm Rv i4h Zn
          U S i4l o1)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC19#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 12 11)) == (0b00#2 : (BitVec 2))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 6 3)) == (0x2#4 : (BitVec 4)))))) : Bool) : Bool), 2608, (do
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
            10 1)
        let Zn :=
          (BitVec.slice
            __opcode
            7 3)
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
            1 2)
        let o1 :=
          (BitVec.slice
            __opcode
            0 1)
        (decode_UMLALL_ZA_ZZi_D4xi
          Zm Rv
          i3h Zn U
          S i3l o1)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC19#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 12 11)) == (0b00#2 : (BitVec 2))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 6 3)) == (0x3#4 : (BitVec 4)))))) : Bool) : Bool), 2609, (do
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
            1)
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
            1
            2)
        let o1 :=
          (BitVec.slice
            __opcode
            0
            1)
        (decode_UMLSLL_ZA_ZZi_D4xi
          Zm
          Rv
          i3h
          Zn U
          S
          i3l
          o1)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC19#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 12 11)) == (0b00#2 : (BitVec 2))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 6 3)) == (0x0#4 : (BitVec 4)))))) : Bool) : Bool), 2610, (do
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
            1)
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
            1
            2)
        let o1 :=
          (BitVec.slice
            __opcode
            0
            1)
        (decode_SMLALL_ZA_ZZi_D4xi
          Zm
          Rv
          i3h
          Zn
          U
          S
          i3l
          o1)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC19#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 12 11)) == (0b00#2 : (BitVec 2))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 6 3)) == (0x1#4 : (BitVec 4)))))) : Bool) : Bool), 2611, (do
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
            1)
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
            1
            2)
        let o1 :=
          (BitVec.slice
            __opcode
            0
            1)
        (decode_SMLSLL_ZA_ZZi_D4xi
          Zm
          Rv
          i3h
          Zn
          U
          S
          i3l
          o1)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC16#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b011#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 4 3)) == (0b10#2 : (BitVec 2)))))) : Bool) : Bool), 2612, (do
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
        let off3 :=
          (BitVec.slice
            __opcode
            0
            3)
        (decode_UMLAL_ZA_ZZV_1
          Zm
          Rv
          Zn
          U
          S
          off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC16#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b011#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 4 3)) == (0b11#2 : (BitVec 2)))))) : Bool) : Bool), 2613, (do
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
        let off3 :=
          (BitVec.slice
            __opcode
            0
            3)
        (decode_UMLSL_ZA_ZZV_1
          Zm
          Rv
          Zn
          U
          S
          off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC16#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b011#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 4 3)) == (0b00#2 : (BitVec 2)))))) : Bool) : Bool), 2614, (do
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
        let off3 :=
          (BitVec.slice
            __opcode
            0
            3)
        (decode_SMLAL_ZA_ZZV_1
          Zm
          Rv
          Zn
          U
          S
          off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC16#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b011#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 4 3)) == (0b01#2 : (BitVec 2)))))) : Bool) : Bool), 2615, (do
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
        let off3 :=
          (BitVec.slice
            __opcode
            0
            3)
        (decode_SMLSL_ZA_ZZV_1
          Zm
          Rv
          Zn
          U
          S
          off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11000001111#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 16 15)) == (0b00#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b010#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 5 2)) == (0x4#4 : (BitVec 4)))))) : Bool) : Bool), 2616, (do
        let Zm :=
          (BitVec.slice
            __opcode
            17
            4)
        let Rv :=
          (BitVec.slice
            __opcode
            13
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
        let off2 :=
          (BitVec.slice
            __opcode
            0
            2)
        (decode_UMLAL_ZA_ZZW_2x2
          Zm
          Rv
          Zn
          U
          S
          off2)
        (pure false))⟩ ]

end
end IsaWitness.Std.Cycle.RegistryV2.Model
