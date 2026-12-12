/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Site
public import ArmFull.Fn.M1078

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.exception

def sMESeg9Sites (__opcode : BitVec 32) : List (Site Bool) := [
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC15#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 12 12)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 5 3)) == (0b110#3 : (BitVec 3)))))) : Bool) : Bool), 2523, (do
        let Zm := (BitVec.slice __opcode 16 4)
        let Rv := (BitVec.slice __opcode 13 2)
        let i2 := (BitVec.slice __opcode 10 2)
        let Zn := (BitVec.slice __opcode 6 4)
        let U := (BitVec.slice __opcode 4 1)
        let off3 := (BitVec.slice __opcode 0 3)
        (decode_UDOT_ZA_ZZi_S2xi Zm Rv i2 Zn U off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC15#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 12 12)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 5 3)) == (0b100#3 : (BitVec 3)))))) : Bool) : Bool), 2524, (do
        let Zm := (BitVec.slice __opcode 16 4)
        let Rv := (BitVec.slice __opcode 13 2)
        let i2 := (BitVec.slice __opcode 10 2)
        let Zn := (BitVec.slice __opcode 6 4)
        let U := (BitVec.slice __opcode 4 1)
        let off3 := (BitVec.slice __opcode 0 3)
        (decode_SDOT_ZA_ZZi_S2xi Zm Rv i2 Zn U off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC15#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 12 12)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 5 3)) == (0b101#3 : (BitVec 3)))))) : Bool) : Bool), 2525, (do
        let Zm := (BitVec.slice __opcode 16 4)
        let Rv := (BitVec.slice __opcode 13 2)
        let i2 := (BitVec.slice __opcode 10 2)
        let Zn := (BitVec.slice __opcode 6 4)
        let U := (BitVec.slice __opcode 4 1)
        let off3 := (BitVec.slice __opcode 0 3)
        (decode_USDOT_ZA_ZZi_S2xi Zm Rv i2 Zn U off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC15#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 12 12)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 5 3)) == (0b111#3 : (BitVec 3)))))) : Bool) : Bool), 2526, (do
        let Zm := (BitVec.slice __opcode 16 4)
        let Rv := (BitVec.slice __opcode 13 2)
        let i2 := (BitVec.slice __opcode 10 2)
        let Zn := (BitVec.slice __opcode 6 4)
        let U := (BitVec.slice __opcode 4 1)
        let off3 := (BitVec.slice __opcode 0 3)
        (decode_SUDOT_ZA_ZZi_S2xi Zm Rv i2 Zn U off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC1D#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 12 11)) == (0b00#2 : (BitVec 2))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 5 3)) == (0b011#3 : (BitVec 3)))))) : Bool) : Bool), 2527, (do
        let Zm := (BitVec.slice __opcode 16 4)
        let Rv := (BitVec.slice __opcode 13 2)
        let i1 := (BitVec.slice __opcode 10 1)
        let Zn := (BitVec.slice __opcode 6 4)
        let U := (BitVec.slice __opcode 4 1)
        let off3 := (BitVec.slice __opcode 0 3)
        (decode_UDOT_ZA_ZZi_D2xi Zm Rv i1 Zn U off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC1D#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 12 11)) == (0b00#2 : (BitVec 2))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 5 3)) == (0b001#3 : (BitVec 3)))))) : Bool) : Bool), 2528, (do
        let Zm := (BitVec.slice __opcode 16 4)
        let Rv := (BitVec.slice __opcode 13 2)
        let i1 := (BitVec.slice __opcode 10 1)
        let Zn := (BitVec.slice __opcode 6 4)
        let U := (BitVec.slice __opcode 4 1)
        let off3 := (BitVec.slice __opcode 0 3)
        (decode_SDOT_ZA_ZZi_D2xi Zm Rv i1 Zn U off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC15#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 12 12)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 6 3)) == (0x6#4 : (BitVec 4)))))) : Bool) : Bool), 2529, (do
        let Zm := (BitVec.slice __opcode 16 4)
        let Rv := (BitVec.slice __opcode 13 2)
        let i2 := (BitVec.slice __opcode 10 2)
        let Zn := (BitVec.slice __opcode 7 3)
        let U := (BitVec.slice __opcode 4 1)
        let off3 := (BitVec.slice __opcode 0 3)
        (decode_UDOT_ZA_ZZi_S4xi Zm Rv i2 Zn U off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC15#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 12 12)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 6 3)) == (0x4#4 : (BitVec 4)))))) : Bool) : Bool), 2530, (do
        let Zm := (BitVec.slice __opcode 16 4)
        let Rv := (BitVec.slice __opcode 13 2)
        let i2 := (BitVec.slice __opcode 10 2)
        let Zn := (BitVec.slice __opcode 7 3)
        let U := (BitVec.slice __opcode 4 1)
        let off3 := (BitVec.slice __opcode 0 3)
        (decode_SDOT_ZA_ZZi_S4xi Zm Rv i2 Zn U off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC15#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 12 12)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 6 3)) == (0x5#4 : (BitVec 4)))))) : Bool) : Bool), 2531, (do
        let Zm := (BitVec.slice __opcode 16 4)
        let Rv := (BitVec.slice __opcode 13 2)
        let i2 := (BitVec.slice __opcode 10 2)
        let Zn := (BitVec.slice __opcode 7 3)
        let U := (BitVec.slice __opcode 4 1)
        let off3 := (BitVec.slice __opcode 0 3)
        (decode_USDOT_ZA_ZZi_S4xi Zm Rv i2 Zn U off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC15#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 12 12)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 6 3)) == (0x7#4 : (BitVec 4)))))) : Bool) : Bool), 2532, (do
        let Zm := (BitVec.slice __opcode 16 4)
        let Rv := (BitVec.slice __opcode 13 2)
        let i2 := (BitVec.slice __opcode 10 2)
        let Zn := (BitVec.slice __opcode 7 3)
        let U := (BitVec.slice __opcode 4 1)
        let off3 := (BitVec.slice __opcode 0 3)
        (decode_SUDOT_ZA_ZZi_S4xi Zm Rv i2 Zn U off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC1D#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 12 11)) == (0b00#2 : (BitVec 2))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 6 3)) == (0x3#4 : (BitVec 4)))))) : Bool) : Bool), 2533, (do
        let Zm := (BitVec.slice __opcode 16 4)
        let Rv := (BitVec.slice __opcode 13 2)
        let i1 := (BitVec.slice __opcode 10 1)
        let Zn := (BitVec.slice __opcode 7 3)
        let U := (BitVec.slice __opcode 4 1)
        let off3 := (BitVec.slice __opcode 0 3)
        (decode_UDOT_ZA_ZZi_D4xi Zm Rv i1 Zn U off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC1D#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 12 11)) == (0b00#2 : (BitVec 2))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 6 3)) == (0x1#4 : (BitVec 4)))))) : Bool) : Bool), 2534, (do
        let Zm := (BitVec.slice __opcode 16 4)
        let Rv := (BitVec.slice __opcode 13 2)
        let i1 := (BitVec.slice __opcode 10 1)
        let Zn := (BitVec.slice __opcode 7 3)
        let U := (BitVec.slice __opcode 4 1)
        let off3 := (BitVec.slice __opcode 0 3)
        (decode_SDOT_ZA_ZZi_D4xi Zm Rv i1 Zn U off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC15#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 12 12)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 6 3)) == (0x6#4 : (BitVec 4)))))) : Bool) : Bool), 2535, (do
        let Zm := (BitVec.slice __opcode 16 4)
        let Rv := (BitVec.slice __opcode 13 2)
        let i2 := (BitVec.slice __opcode 10 2)
        let Zn := (BitVec.slice __opcode 7 3)
        let U := (BitVec.slice __opcode 4 1)
        let off3 := (BitVec.slice __opcode 0 3)
        (decode_UVDOT_ZA_ZZi_S4xi Zm Rv i2 Zn U off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC15#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 12 12)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 6 3)) == (0x4#4 : (BitVec 4)))))) : Bool) : Bool), 2536, (do
        let Zm := (BitVec.slice __opcode 16 4)
        let Rv := (BitVec.slice __opcode 13 2)
        let i2 := (BitVec.slice __opcode 10 2)
        let Zn := (BitVec.slice __opcode 7 3)
        let U := (BitVec.slice __opcode 4 1)
        let off3 := (BitVec.slice __opcode 0 3)
        (decode_SVDOT_ZA_ZZi_S4xi Zm Rv i2 Zn U
          off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC15#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 12 12)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 6 3)) == (0x5#4 : (BitVec 4)))))) : Bool) : Bool), 2537, (do
        let Zm := (BitVec.slice __opcode 16 4)
        let Rv := (BitVec.slice __opcode 13 2)
        let i2 := (BitVec.slice __opcode 10 2)
        let Zn := (BitVec.slice __opcode 7 3)
        let U := (BitVec.slice __opcode 4 1)
        let off3 :=
          (BitVec.slice __opcode 0 3)
        (decode_USVDOT_ZA_ZZi_S4xi Zm Rv i2 Zn
          U off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC15#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 12 12)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 6 3)) == (0x7#4 : (BitVec 4)))))) : Bool) : Bool), 2538, (do
        let Zm :=
          (BitVec.slice __opcode 16 4)
        let Rv :=
          (BitVec.slice __opcode 13 2)
        let i2 :=
          (BitVec.slice __opcode 10 2)
        let Zn :=
          (BitVec.slice __opcode 7 3)
        let U :=
          (BitVec.slice __opcode 4 1)
        let off3 :=
          (BitVec.slice __opcode 0 3)
        (decode_SUVDOT_ZA_ZZi_S4xi Zm Rv
          i2 Zn U off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC1D#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 12 11)) == (0b01#2 : (BitVec 2))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 6 3)) == (0x3#4 : (BitVec 4)))))) : Bool) : Bool), 2539, (do
        let Zm :=
          (BitVec.slice __opcode 16 4)
        let Rv :=
          (BitVec.slice __opcode 13 2)
        let i1 :=
          (BitVec.slice __opcode 10 1)
        let Zn :=
          (BitVec.slice __opcode 7 3)
        let U :=
          (BitVec.slice __opcode 4 1)
        let off3 :=
          (BitVec.slice __opcode 0 3)
        (decode_UVDOT_ZA_ZZi_D4xi Zm
          Rv i1 Zn U off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC1D#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 12 11)) == (0b01#2 : (BitVec 2))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 6 3)) == (0x1#4 : (BitVec 4)))))) : Bool) : Bool), 2540, (do
        let Zm :=
          (BitVec.slice __opcode
            16 4)
        let Rv :=
          (BitVec.slice __opcode
            13 2)
        let i1 :=
          (BitVec.slice __opcode
            10 1)
        let Zn :=
          (BitVec.slice __opcode 7
            3)
        let U :=
          (BitVec.slice __opcode 4
            1)
        let off3 :=
          (BitVec.slice __opcode 0
            3)
        (decode_SVDOT_ZA_ZZi_D4xi
          Zm Rv i1 Zn U off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11000001111#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 16 15)) == (0b00#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b101#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 5 3)) == (0b011#3 : (BitVec 3)))))) : Bool) : Bool), 2541, (do
        let Zm :=
          (BitVec.slice
            __opcode 17 4)
        let Rv :=
          (BitVec.slice
            __opcode 13 2)
        let Zn :=
          (BitVec.slice
            __opcode 6 4)
        let U :=
          (BitVec.slice
            __opcode 4 1)
        let off3 :=
          (BitVec.slice
            __opcode 0 3)
        (decode_UDOT_ZA32_ZZW_2x2
          Zm Rv Zn U off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11000001111#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 16 15)) == (0b00#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b101#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 5 3)) == (0b001#3 : (BitVec 3)))))) : Bool) : Bool), 2542, (do
        let Zm :=
          (BitVec.slice
            __opcode 17 4)
        let Rv :=
          (BitVec.slice
            __opcode 13 2)
        let Zn :=
          (BitVec.slice
            __opcode 6 4)
        let U :=
          (BitVec.slice
            __opcode 4 1)
        let off3 :=
          (BitVec.slice
            __opcode 0 3)
        (decode_SDOT_ZA32_ZZW_2x2
          Zm Rv Zn U off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC16#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b101#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 4 3)) == (0b11#2 : (BitVec 2)))))) : Bool) : Bool), 2543, (do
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
        let off3 :=
          (BitVec.slice
            __opcode 0
            3)
        (decode_UDOT_ZA32_ZZV_2x1
          Zm Rv Zn U
          off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC16#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b101#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 4 3)) == (0b01#2 : (BitVec 2)))))) : Bool) : Bool), 2544, (do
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
        let off3 :=
          (BitVec.slice
            __opcode
            0 3)
        (decode_SDOT_ZA32_ZZV_2x1
          Zm Rv Zn
          U off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11000001111#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 17 15)) == (0b010#3 : (BitVec 3))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b101#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 6 3)) == (0x3#4 : (BitVec 4)))))) : Bool) : Bool), 2545, (do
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
        let U :=
          (BitVec.slice
            __opcode
            4
            1)
        let off3 :=
          (BitVec.slice
            __opcode
            0
            3)
        (decode_UDOT_ZA32_ZZW_4x4
          Zm
          Rv
          Zn U
          off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11000001111#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 17 15)) == (0b010#3 : (BitVec 3))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b101#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 6 3)) == (0x1#4 : (BitVec 4)))))) : Bool) : Bool), 2546, (do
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
        let U :=
          (BitVec.slice
            __opcode
            4
            1)
        let off3 :=
          (BitVec.slice
            __opcode
            0
            3)
        (decode_SDOT_ZA32_ZZW_4x4
          Zm
          Rv
          Zn
          U
          off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC17#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b101#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 4 3)) == (0b11#2 : (BitVec 2)))))) : Bool) : Bool), 2547, (do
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
        let off3 :=
          (BitVec.slice
            __opcode
            0
            3)
        (decode_UDOT_ZA32_ZZV_4x1
          Zm
          Rv
          Zn
          U
          off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC17#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b101#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 4 3)) == (0b01#2 : (BitVec 2)))))) : Bool) : Bool), 2548, (do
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
        let off3 :=
          (BitVec.slice
            __opcode
            0
            3)
        (decode_SDOT_ZA32_ZZV_4x1
          Zm
          Rv
          Zn
          U
          off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC15#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 12 12)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 5 3)) == (0b010#3 : (BitVec 3)))))) : Bool) : Bool), 2549, (do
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
        let U :=
          (BitVec.slice
            __opcode
            4
            1)
        let off3 :=
          (BitVec.slice
            __opcode
            0
            3)
        (decode_UDOT_ZA32_ZZi_2xi
          Zm
          Rv
          i2
          Zn
          U
          off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC15#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 12 12)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 5 3)) == (0b000#3 : (BitVec 3)))))) : Bool) : Bool), 2550, (do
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
        let U :=
          (BitVec.slice
            __opcode
            4
            1)
        let off3 :=
          (BitVec.slice
            __opcode
            0
            3)
        (decode_SDOT_ZA32_ZZi_2xi
          Zm
          Rv
          i2
          Zn
          U
          off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC15#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 12 12)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 6 3)) == (0x2#4 : (BitVec 4)))))) : Bool) : Bool), 2551, (do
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
        let U :=
          (BitVec.slice
            __opcode
            4
            1)
        let off3 :=
          (BitVec.slice
            __opcode
            0
            3)
        (decode_UDOT_ZA32_ZZi_4xi
          Zm
          Rv
          i2
          Zn
          U
          off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC15#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 12 12)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 6 3)) == (0x0#4 : (BitVec 4)))))) : Bool) : Bool), 2552, (do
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
        let U :=
          (BitVec.slice
            __opcode
            4
            1)
        let off3 :=
          (BitVec.slice
            __opcode
            0
            3)
        (decode_SDOT_ZA32_ZZi_4xi
          Zm
          Rv
          i2
          Zn
          U
          off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC15#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 12 12)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 5 3)) == (0b110#3 : (BitVec 3)))))) : Bool) : Bool), 2553, (do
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
        let U :=
          (BitVec.slice
            __opcode
            4
            1)
        let off3 :=
          (BitVec.slice
            __opcode
            0
            3)
        (decode_UVDOT_ZA32_ZZi_2xi
          Zm
          Rv
          i2
          Zn
          U
          off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC15#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 12 12)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 5 3)) == (0b100#3 : (BitVec 3)))))) : Bool) : Bool), 2554, (do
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
        let U :=
          (BitVec.slice
            __opcode
            4
            1)
        let off3 :=
          (BitVec.slice
            __opcode
            0
            3)
        (decode_SVDOT_ZA32_ZZi_2xi
          Zm
          Rv
          i2
          Zn
          U
          off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b110000010#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 21 20)) == (0b10#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b001#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 4 2)) == (0b100#3 : (BitVec 3))))))) : Bool) : Bool), 2555, (do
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
        let off2 :=
          (BitVec.slice
            __opcode
            0
            2)
        (decode_UMLALL_ZA_ZZV_1
          sz
          Zm
          Rv
          Zn
          U
          S
          off2)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b110000010#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 21 20)) == (0b10#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b001#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 4 2)) == (0b110#3 : (BitVec 3))))))) : Bool) : Bool), 2556, (do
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
        let off2 :=
          (BitVec.slice
            __opcode
            0
            2)
        (decode_UMLSLL_ZA_ZZV_1
          sz
          Zm
          Rv
          Zn
          U
          S
          off2)
        (pure false))⟩ ]

end
end IsaWitness.Std.Cycle.RegistryV2.Model
