/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Site
public import ArmFull.Fn.M1323

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.exception

def sMESeg7Sites (real : Type) [SailReal real] (__opcode : BitVec 32) : List (Site Bool) := [
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11000001101#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 17 15)) == (0b010#3 : (BitVec 3))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b010#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 5) (Sail.BitVec.extractLsb __opcode 6 2)) == (0b00000#5 : (BitVec 5)))))) : Bool) : Bool), 2446, (do
        let Zm := (BitVec.slice __opcode 18 3)
        let Rv := (BitVec.slice __opcode 13 2)
        let Zn := (BitVec.slice __opcode 7 3)
        let S := (BitVec.slice __opcode 3 1)
        let off2 := (BitVec.slice __opcode 0 2)
        (decode_FMLAL_ZA_ZZW_4x4 (real := real) Zm Rv Zn S off2)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC13#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b010#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 4 2)) == (0b000#3 : (BitVec 3)))))) : Bool) : Bool), 2447, (do
        let Zm := (BitVec.slice __opcode 16 4)
        let Rv := (BitVec.slice __opcode 13 2)
        let Zn := (BitVec.slice __opcode 5 5)
        let S := (BitVec.slice __opcode 3 1)
        let off2 := (BitVec.slice __opcode 0 2)
        (decode_FMLAL_ZA_ZZV_4x1 (real := real) Zm Rv Zn S off2)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC18#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 12 12)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 4 3)) == (0b00#2 : (BitVec 2))))) : Bool) : Bool), 2448, (do
        let Zm := (BitVec.slice __opcode 16 4)
        let i3h := (BitVec.slice __opcode 15 1)
        let Rv := (BitVec.slice __opcode 13 2)
        let i3l := (BitVec.slice __opcode 10 2)
        let Zn := (BitVec.slice __opcode 5 5)
        let S := (BitVec.slice __opcode 3 1)
        let off3 := (BitVec.slice __opcode 0 3)
        (decode_FMLAL_ZA_ZZi_1 (real := real) Zm i3h Rv i3l Zn S off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC19#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 12 12)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 5 3)) == (0b000#3 : (BitVec 3)))))) : Bool) : Bool), 2449, (do
        let Zm := (BitVec.slice __opcode 16 4)
        let Rv := (BitVec.slice __opcode 13 2)
        let i3h := (BitVec.slice __opcode 10 2)
        let Zn := (BitVec.slice __opcode 6 4)
        let S := (BitVec.slice __opcode 3 1)
        let i3l := (BitVec.slice __opcode 2 1)
        let off2 := (BitVec.slice __opcode 0 2)
        (decode_FMLAL_ZA_ZZi_2xi (real := real) Zm Rv i3h Zn S i3l off2)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC19#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 12 12)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 6 3)) == (0x0#4 : (BitVec 4)))))) : Bool) : Bool), 2450, (do
        let Zm := (BitVec.slice __opcode 16 4)
        let Rv := (BitVec.slice __opcode 13 2)
        let i3h := (BitVec.slice __opcode 10 2)
        let Zn := (BitVec.slice __opcode 7 3)
        let S := (BitVec.slice __opcode 3 1)
        let i3l := (BitVec.slice __opcode 2 1)
        let off2 := (BitVec.slice __opcode 0 2)
        (decode_FMLAL_ZA_ZZi_4xi (real := real) Zm Rv i3h Zn S i3l off2)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC12#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b011#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 4 3)) == (0b01#2 : (BitVec 2)))))) : Bool) : Bool), 2451, (do
        let Zm := (BitVec.slice __opcode 16 4)
        let Rv := (BitVec.slice __opcode 13 2)
        let Zn := (BitVec.slice __opcode 5 5)
        let S := (BitVec.slice __opcode 3 1)
        let off3 := (BitVec.slice __opcode 0 3)
        (decode_FMLSL_ZA_ZZV_1 (real := real) Zm Rv Zn S off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11000001101#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 16 15)) == (0b00#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b010#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 5 2)) == (0x2#4 : (BitVec 4)))))) : Bool) : Bool), 2452, (do
        let Zm := (BitVec.slice __opcode 17 4)
        let Rv := (BitVec.slice __opcode 13 2)
        let Zn := (BitVec.slice __opcode 6 4)
        let S := (BitVec.slice __opcode 3 1)
        let off2 := (BitVec.slice __opcode 0 2)
        (decode_FMLSL_ZA_ZZW_2x2 (real := real) Zm Rv Zn S off2)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC12#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b010#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 4 2)) == (0b010#3 : (BitVec 3)))))) : Bool) : Bool), 2453, (do
        let Zm := (BitVec.slice __opcode 16 4)
        let Rv := (BitVec.slice __opcode 13 2)
        let Zn := (BitVec.slice __opcode 5 5)
        let S := (BitVec.slice __opcode 3 1)
        let off2 := (BitVec.slice __opcode 0 2)
        (decode_FMLSL_ZA_ZZV_2x1 (real := real) Zm Rv Zn S off2)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11000001101#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 17 15)) == (0b010#3 : (BitVec 3))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b010#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 5) (Sail.BitVec.extractLsb __opcode 6 2)) == (0b00010#5 : (BitVec 5)))))) : Bool) : Bool), 2454, (do
        let Zm := (BitVec.slice __opcode 18 3)
        let Rv := (BitVec.slice __opcode 13 2)
        let Zn := (BitVec.slice __opcode 7 3)
        let S := (BitVec.slice __opcode 3 1)
        let off2 := (BitVec.slice __opcode 0 2)
        (decode_FMLSL_ZA_ZZW_4x4 (real := real) Zm Rv Zn S off2)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC13#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b010#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 4 2)) == (0b010#3 : (BitVec 3)))))) : Bool) : Bool), 2455, (do
        let Zm := (BitVec.slice __opcode 16 4)
        let Rv := (BitVec.slice __opcode 13 2)
        let Zn := (BitVec.slice __opcode 5 5)
        let S := (BitVec.slice __opcode 3 1)
        let off2 := (BitVec.slice __opcode 0 2)
        (decode_FMLSL_ZA_ZZV_4x1 (real := real) Zm Rv Zn S off2)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC18#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 12 12)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 4 3)) == (0b01#2 : (BitVec 2))))) : Bool) : Bool), 2456, (do
        let Zm := (BitVec.slice __opcode 16 4)
        let i3h := (BitVec.slice __opcode 15 1)
        let Rv := (BitVec.slice __opcode 13 2)
        let i3l := (BitVec.slice __opcode 10 2)
        let Zn := (BitVec.slice __opcode 5 5)
        let S := (BitVec.slice __opcode 3 1)
        let off3 := (BitVec.slice __opcode 0 3)
        (decode_FMLSL_ZA_ZZi_1 (real := real) Zm i3h Rv i3l Zn S off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC19#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 12 12)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 5 3)) == (0b001#3 : (BitVec 3)))))) : Bool) : Bool), 2457, (do
        let Zm := (BitVec.slice __opcode 16 4)
        let Rv := (BitVec.slice __opcode 13 2)
        let i3h := (BitVec.slice __opcode 10 2)
        let Zn := (BitVec.slice __opcode 6 4)
        let S := (BitVec.slice __opcode 3 1)
        let i3l := (BitVec.slice __opcode 2 1)
        let off2 := (BitVec.slice __opcode 0 2)
        (decode_FMLSL_ZA_ZZi_2xi (real := real) Zm Rv i3h Zn S i3l off2)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC19#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 12 12)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 6 3)) == (0x1#4 : (BitVec 4)))))) : Bool) : Bool), 2458, (do
        let Zm := (BitVec.slice __opcode 16 4)
        let Rv := (BitVec.slice __opcode 13 2)
        let i3h := (BitVec.slice __opcode 10 2)
        let Zn := (BitVec.slice __opcode 7 3)
        let S := (BitVec.slice __opcode 3 1)
        let i3l := (BitVec.slice __opcode 2 1)
        let off2 := (BitVec.slice __opcode 0 2)
        (decode_FMLSL_ZA_ZZi_4xi (real := real) Zm Rv i3h Zn S i3l
          off2)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0xC1#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 16 5)) == (0x588#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (0#1 : (BitVec 1)))))) : Bool) : Bool), 2459, (do
        let size := (BitVec.slice __opcode 22 2)
        let Zm := (BitVec.slice __opcode 17 4)
        let Zdn := (BitVec.slice __opcode 1 4)
        (decode_FMAX_MZ_ZZW_2x2 (real := real) size Zm Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0xC1#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 21 20)) == (0b10#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 15 5)) == (0b10100001000#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (0#1 : (BitVec 1)))))) : Bool) : Bool), 2460, (do
        let size :=
          (BitVec.slice __opcode 22 2)
        let Zm := (BitVec.slice __opcode 16 4)
        let Zdn := (BitVec.slice __opcode 1 4)
        (decode_FMAX_MZ_ZZV_2x1 (real := real) size Zm Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0xC1#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 16 5)) == (0x588#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (1#1 : (BitVec 1)))))) : Bool) : Bool), 2461, (do
        let size :=
          (BitVec.slice __opcode 22 2)
        let Zm :=
          (BitVec.slice __opcode 17 4)
        let Zdn :=
          (BitVec.slice __opcode 1 4)
        (decode_FMIN_MZ_ZZW_2x2 (real := real) size Zm
          Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0xC1#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 21 20)) == (0b10#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 15 5)) == (0b10100001000#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (1#1 : (BitVec 1)))))) : Bool) : Bool), 2462, (do
        let size :=
          (BitVec.slice __opcode 22 2)
        let Zm :=
          (BitVec.slice __opcode 16 4)
        let Zdn :=
          (BitVec.slice __opcode 1 4)
        (decode_FMIN_MZ_ZZV_2x1 (real := real) size
          Zm Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0xC1#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 13) (Sail.BitVec.extractLsb __opcode 17 5)) == (0b0010111001000#13 : (BitVec 13))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b00#2 : (BitVec 2)))))) : Bool) : Bool), 2463, (do
        let size :=
          (BitVec.slice __opcode
            22 2)
        let Zm :=
          (BitVec.slice __opcode
            18 3)
        let Zdn :=
          (BitVec.slice __opcode 2
            3)
        (decode_FMAX_MZ_ZZW_4x4 (real := real)
          size Zm Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0xC1#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 21 20)) == (0b10#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 15 5)) == (0b10101001000#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b00#2 : (BitVec 2)))))) : Bool) : Bool), 2464, (do
        let size :=
          (BitVec.slice
            __opcode 22 2)
        let Zm :=
          (BitVec.slice
            __opcode 16 4)
        let Zdn :=
          (BitVec.slice
            __opcode 2 3)
        (decode_FMAX_MZ_ZZV_4x1 (real := real)
          size Zm Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0xC1#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 13) (Sail.BitVec.extractLsb __opcode 17 5)) == (0b0010111001000#13 : (BitVec 13))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b01#2 : (BitVec 2)))))) : Bool) : Bool), 2465, (do
        let size :=
          (BitVec.slice
            __opcode 22 2)
        let Zm :=
          (BitVec.slice
            __opcode 18 3)
        let Zdn :=
          (BitVec.slice
            __opcode 2 3)
        (decode_FMIN_MZ_ZZW_4x4 (real := real)
          size Zm Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0xC1#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 21 20)) == (0b10#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 15 5)) == (0b10101001000#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b01#2 : (BitVec 2)))))) : Bool) : Bool), 2466, (do
        let size :=
          (BitVec.slice
            __opcode
            22 2)
        let Zm :=
          (BitVec.slice
            __opcode
            16 4)
        let Zdn :=
          (BitVec.slice
            __opcode 2
            3)
        (decode_FMIN_MZ_ZZV_4x1 (real := real)
          size Zm Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0xC1#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 16 5)) == (0x589#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (0#1 : (BitVec 1)))))) : Bool) : Bool), 2467, (do
        let size :=
          (BitVec.slice
            __opcode
            22 2)
        let Zm :=
          (BitVec.slice
            __opcode
            17 4)
        let Zdn :=
          (BitVec.slice
            __opcode
            1 4)
        (decode_FMAXNM_MZ_ZZW_2x2 (real := real)
          size Zm
          Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0xC1#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 21 20)) == (0b10#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 15 5)) == (0b10100001001#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (0#1 : (BitVec 1)))))) : Bool) : Bool), 2468, (do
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
        (decode_FMAXNM_MZ_ZZV_2x1 (real := real)
          size
          Zm
          Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0xC1#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 16 5)) == (0x589#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (1#1 : (BitVec 1)))))) : Bool) : Bool), 2469, (do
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
        (decode_FMINNM_MZ_ZZW_2x2 (real := real)
          size
          Zm
          Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0xC1#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 21 20)) == (0b10#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 15 5)) == (0b10100001001#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (1#1 : (BitVec 1)))))) : Bool) : Bool), 2470, (do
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
        (decode_FMINNM_MZ_ZZV_2x1 (real := real)
          size
          Zm
          Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0xC1#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 13) (Sail.BitVec.extractLsb __opcode 17 5)) == (0b0010111001001#13 : (BitVec 13))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b00#2 : (BitVec 2)))))) : Bool) : Bool), 2471, (do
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
        (decode_FMAXNM_MZ_ZZW_4x4 (real := real)
          size
          Zm
          Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0xC1#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 21 20)) == (0b10#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 15 5)) == (0b10101001001#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b00#2 : (BitVec 2)))))) : Bool) : Bool), 2472, (do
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
            2
            3)
        (decode_FMAXNM_MZ_ZZV_4x1 (real := real)
          size
          Zm
          Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0xC1#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 13) (Sail.BitVec.extractLsb __opcode 17 5)) == (0b0010111001001#13 : (BitVec 13))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b01#2 : (BitVec 2)))))) : Bool) : Bool), 2473, (do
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
        (decode_FMINNM_MZ_ZZW_4x4 (real := real)
          size
          Zm
          Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0xC1#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 21 20)) == (0b10#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 15 5)) == (0b10101001001#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b01#2 : (BitVec 2)))))) : Bool) : Bool), 2474, (do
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
            2
            3)
        (decode_FMINNM_MZ_ZZV_4x1 (real := real)
          size
          Zm
          Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0xC1#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b110000#6 : (BitVec 6))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (0#1 : (BitVec 1)))))) : Bool) : Bool), 2475, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let Zm :=
          (BitVec.slice
            __opcode
            16
            5)
        let Zn :=
          (BitVec.slice
            __opcode
            5
            5)
        let Zd :=
          (BitVec.slice
            __opcode
            1
            4)
        (decode_FCLAMP_MZ_ZZ_2 (real := real)
          size
          Zm
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0xC1#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b110010#6 : (BitVec 6))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b00#2 : (BitVec 2)))))) : Bool) : Bool), 2476, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let Zm :=
          (BitVec.slice
            __opcode
            16
            5)
        let Zn :=
          (BitVec.slice
            __opcode
            5
            5)
        let Zd :=
          (BitVec.slice
            __opcode
            2
            3)
        (decode_FCLAMP_MZ_ZZ_4 (real := real)
          size
          Zm
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b1100000101100000111000#22 : (BitVec 22))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 5 5)) == (0#1 : (BitVec 1)))) : Bool) : Bool), 2477, (do
        let Zn :=
          (BitVec.slice
            __opcode
            6
            4)
        let N :=
          (BitVec.slice
            __opcode
            5
            1)
        let Zd :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_BFCVT_Z_MZ2__ (real := real)
          Zn
          N
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b1100000100100000111000#22 : (BitVec 22))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 5 5)) == (0#1 : (BitVec 1)))) : Bool) : Bool), 2478, (do
        let Zn :=
          (BitVec.slice
            __opcode
            6
            4)
        let N :=
          (BitVec.slice
            __opcode
            5
            1)
        let Zd :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_FCVT_Z_MZ2__ (real := real)
          Zn
          N
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b1100000101100000111000#22 : (BitVec 22))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 5 5)) == (1#1 : (BitVec 1)))) : Bool) : Bool), 2479, (do
        let Zn :=
          (BitVec.slice
            __opcode
            6
            4)
        let N :=
          (BitVec.slice
            __opcode
            5
            1)
        let Zd :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_BFCVTN_Z_MZ2__ (real := real)
          Zn
          N
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b1100000100100000111000#22 : (BitVec 22))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 5 5)) == (1#1 : (BitVec 1)))) : Bool) : Bool), 2480, (do
        let Zn :=
          (BitVec.slice
            __opcode
            6
            4)
        let N :=
          (BitVec.slice
            __opcode
            5
            1)
        let Zd :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_FCVTN_Z_MZ2__ (real := real)
          Zn
          N
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b1100000100100001111000#22 : (BitVec 22))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 5 5)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 2481, (do
        let Zn :=
          (BitVec.slice
            __opcode
            6
            4)
        let U :=
          (BitVec.slice
            __opcode
            5
            1)
        let Zd :=
          (BitVec.slice
            __opcode
            1
            4)
        (decode_FCVTZU_MZ_Z_2 (real := real)
          Zn
          U
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b1100000100110001111000#22 : (BitVec 22))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 6 5)) == (0b01#2 : (BitVec 2))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b00#2 : (BitVec 2))))) : Bool) : Bool), 2482, (do
        let Zn :=
          (BitVec.slice
            __opcode
            7
            3)
        let U :=
          (BitVec.slice
            __opcode
            5
            1)
        let Zd :=
          (BitVec.slice
            __opcode
            2
            3)
        (decode_FCVTZU_MZ_Z_4 (real := real)
          Zn
          U
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b1100000100100001111000#22 : (BitVec 22))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 5 5)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 2483, (do
        let Zn :=
          (BitVec.slice
            __opcode
            6
            4)
        let U :=
          (BitVec.slice
            __opcode
            5
            1)
        let Zd :=
          (BitVec.slice
            __opcode
            1
            4)
        (decode_FCVTZS_MZ_Z_2 (real := real)
          Zn
          U
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b1100000100110001111000#22 : (BitVec 22))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 6 5)) == (0b00#2 : (BitVec 2))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b00#2 : (BitVec 2))))) : Bool) : Bool), 2484, (do
        let Zn :=
          (BitVec.slice
            __opcode
            7
            3)
        let U :=
          (BitVec.slice
            __opcode
            5
            1)
        let Zd :=
          (BitVec.slice
            __opcode
            2
            3)
        (decode_FCVTZS_MZ_Z_4 (real := real)
          Zn
          U
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b1100000100100010111000#22 : (BitVec 22))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 5 5)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 2485, (do
        let Zn :=
          (BitVec.slice
            __opcode
            6
            4)
        let U :=
          (BitVec.slice
            __opcode
            5
            1)
        let Zd :=
          (BitVec.slice
            __opcode
            1
            4)
        (decode_UCVTF_MZ_Z_2 (real := real)
          Zn
          U
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b1100000100110010111000#22 : (BitVec 22))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 6 5)) == (0b01#2 : (BitVec 2))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b00#2 : (BitVec 2))))) : Bool) : Bool), 2486, (do
        let Zn :=
          (BitVec.slice
            __opcode
            7
            3)
        let U :=
          (BitVec.slice
            __opcode
            5
            1)
        let Zd :=
          (BitVec.slice
            __opcode
            2
            3)
        (decode_UCVTF_MZ_Z_4 (real := real)
          Zn
          U
          Zd)
        (pure false))⟩ ]

end
end IsaWitness.Std.Cycle.RegistryV2.Model
