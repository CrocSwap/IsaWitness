/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Site
public import ArmFull.Fn.M1326

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.exception

def sMESeg16Sites (real : Type) [SailReal real] (__opcode : BitVec 32) : List (Site Unit) := [
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11000001101#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 17 15)) == (0b010#3 : (BitVec 3))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b100#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 6 3)) == (0x3#4 : (BitVec 4)))))) : Bool) : Bool), 2778, (do
        let sz := (BitVec.slice __opcode 22 1)
        let Zm := (BitVec.slice __opcode 18 3)
        let Rv := (BitVec.slice __opcode 13 2)
        let Zn := (BitVec.slice __opcode 7 3)
        let S := (BitVec.slice __opcode 4 1)
        let off3 := (BitVec.slice __opcode 0 3)
        (decode_FMLS_ZA_ZZW_4x4_16 (real := real) sz Zm Rv Zn S off3))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11000001111#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 17 15)) == (0b010#3 : (BitVec 3))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b100#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 6 3)) == (0x1#4 : (BitVec 4)))))) : Bool) : Bool), 2779, (do
        let sz := (BitVec.slice __opcode 22 1)
        let Zm := (BitVec.slice __opcode 18 3)
        let Rv := (BitVec.slice __opcode 13 2)
        let Zn := (BitVec.slice __opcode 7 3)
        let S := (BitVec.slice __opcode 4 1)
        let off3 := (BitVec.slice __opcode 0 3)
        (decode_BFMLA_ZA_ZZW_4x4_16 (real := real) sz Zm Rv Zn S off3))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11000001111#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 17 15)) == (0b010#3 : (BitVec 3))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b100#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 6 3)) == (0x3#4 : (BitVec 4)))))) : Bool) : Bool), 2780, (do
        let sz := (BitVec.slice __opcode 22 1)
        let Zm := (BitVec.slice __opcode 18 3)
        let Rv := (BitVec.slice __opcode 13 2)
        let Zn := (BitVec.slice __opcode 7 3)
        let S := (BitVec.slice __opcode 4 1)
        let off3 := (BitVec.slice __opcode 0 3)
        (decode_BFMLS_ZA_ZZW_4x4_16 (real := real) sz Zm Rv Zn S off3))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC13#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b111#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 4 3)) == (0b00#2 : (BitVec 2)))))) : Bool) : Bool), 2781, (do
        let sz := (BitVec.slice __opcode 22 1)
        let Zm := (BitVec.slice __opcode 16 4)
        let Rv := (BitVec.slice __opcode 13 2)
        let Zn := (BitVec.slice __opcode 5 5)
        let S := (BitVec.slice __opcode 3 1)
        let off3 := (BitVec.slice __opcode 0 3)
        (decode_FMLA_ZA_ZZV_4x1_16 (real := real) sz Zm Rv Zn S off3))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC13#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b111#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 4 3)) == (0b01#2 : (BitVec 2)))))) : Bool) : Bool), 2782, (do
        let sz := (BitVec.slice __opcode 22 1)
        let Zm := (BitVec.slice __opcode 16 4)
        let Rv := (BitVec.slice __opcode 13 2)
        let Zn := (BitVec.slice __opcode 5 5)
        let S := (BitVec.slice __opcode 3 1)
        let off3 := (BitVec.slice __opcode 0 3)
        (decode_FMLS_ZA_ZZV_4x1_16 (real := real) sz Zm Rv Zn S off3))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC17#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b111#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 4 3)) == (0b00#2 : (BitVec 2)))))) : Bool) : Bool), 2783, (do
        let sz := (BitVec.slice __opcode 22 1)
        let Zm := (BitVec.slice __opcode 16 4)
        let Rv := (BitVec.slice __opcode 13 2)
        let Zn := (BitVec.slice __opcode 5 5)
        let S := (BitVec.slice __opcode 3 1)
        let off3 := (BitVec.slice __opcode 0 3)
        (decode_BFMLA_ZA_ZZV_4x1_16 (real := real) sz Zm Rv Zn S off3))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC17#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b111#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 4 3)) == (0b01#2 : (BitVec 2)))))) : Bool) : Bool), 2784, (do
        let sz := (BitVec.slice __opcode 22 1)
        let Zm := (BitVec.slice __opcode 16 4)
        let Rv := (BitVec.slice __opcode 13 2)
        let Zn := (BitVec.slice __opcode 5 5)
        let S := (BitVec.slice __opcode 3 1)
        let off3 := (BitVec.slice __opcode 0 3)
        (decode_BFMLS_ZA_ZZV_4x1_16 (real := real) sz Zm Rv Zn S off3))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC11#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 12 12)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 5 4)) == (0b00#2 : (BitVec 2)))))) : Bool) : Bool), 2785, (do
        let Zm := (BitVec.slice __opcode 16 4)
        let Rv := (BitVec.slice __opcode 13 2)
        let i3h := (BitVec.slice __opcode 10 2)
        let Zn := (BitVec.slice __opcode 6 4)
        let S := (BitVec.slice __opcode 4 1)
        let i3l := (BitVec.slice __opcode 3 1)
        let off3 := (BitVec.slice __opcode 0 3)
        (decode_FMLA_ZA_ZZi_H2xi (real := real) Zm Rv i3h Zn S i3l off3))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC11#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 12 12)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 5 4)) == (0b01#2 : (BitVec 2)))))) : Bool) : Bool), 2786, (do
        let Zm := (BitVec.slice __opcode 16 4)
        let Rv := (BitVec.slice __opcode 13 2)
        let i3h := (BitVec.slice __opcode 10 2)
        let Zn := (BitVec.slice __opcode 6 4)
        let S := (BitVec.slice __opcode 4 1)
        let i3l := (BitVec.slice __opcode 3 1)
        let off3 := (BitVec.slice __opcode 0 3)
        (decode_FMLS_ZA_ZZi_H2xi (real := real) Zm Rv i3h Zn S i3l off3))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC11#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 12 12)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 5 4)) == (0b10#2 : (BitVec 2)))))) : Bool) : Bool), 2787, (do
        let Zm := (BitVec.slice __opcode 16 4)
        let Rv := (BitVec.slice __opcode 13 2)
        let i3h := (BitVec.slice __opcode 10 2)
        let Zn := (BitVec.slice __opcode 6 4)
        let S := (BitVec.slice __opcode 4 1)
        let i3l := (BitVec.slice __opcode 3 1)
        let off3 := (BitVec.slice __opcode 0 3)
        (decode_BFMLA_ZA_ZZi_H2xi (real := real) Zm Rv i3h Zn S i3l off3))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC11#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 12 12)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 5 4)) == (0b11#2 : (BitVec 2)))))) : Bool) : Bool), 2788, (do
        let Zm := (BitVec.slice __opcode 16 4)
        let Rv := (BitVec.slice __opcode 13 2)
        let i3h := (BitVec.slice __opcode 10 2)
        let Zn := (BitVec.slice __opcode 6 4)
        let S := (BitVec.slice __opcode 4 1)
        let i3l := (BitVec.slice __opcode 3 1)
        let off3 := (BitVec.slice __opcode 0 3)
        (decode_BFMLS_ZA_ZZi_H2xi (real := real) Zm Rv i3h Zn S i3l off3))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC11#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 12 12)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 6 4)) == (0b000#3 : (BitVec 3)))))) : Bool) : Bool), 2789, (do
        let Zm := (BitVec.slice __opcode 16 4)
        let Rv := (BitVec.slice __opcode 13 2)
        let i3h := (BitVec.slice __opcode 10 2)
        let Zn := (BitVec.slice __opcode 7 3)
        let S := (BitVec.slice __opcode 4 1)
        let i3l := (BitVec.slice __opcode 3 1)
        let off3 := (BitVec.slice __opcode 0 3)
        (decode_FMLA_ZA_ZZi_H4xi (real := real) Zm Rv i3h Zn S i3l off3))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC11#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 12 12)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 6 4)) == (0b001#3 : (BitVec 3)))))) : Bool) : Bool), 2790, (do
        let Zm := (BitVec.slice __opcode 16 4)
        let Rv := (BitVec.slice __opcode 13 2)
        let i3h := (BitVec.slice __opcode 10 2)
        let Zn := (BitVec.slice __opcode 7 3)
        let S := (BitVec.slice __opcode 4 1)
        let i3l := (BitVec.slice __opcode 3 1)
        let off3 := (BitVec.slice __opcode 0 3)
        (decode_FMLS_ZA_ZZi_H4xi (real := real) Zm Rv i3h Zn S i3l
          off3))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC11#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 12 12)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 6 4)) == (0b010#3 : (BitVec 3)))))) : Bool) : Bool), 2791, (do
        let Zm := (BitVec.slice __opcode 16 4)
        let Rv := (BitVec.slice __opcode 13 2)
        let i3h := (BitVec.slice __opcode 10 2)
        let Zn := (BitVec.slice __opcode 7 3)
        let S := (BitVec.slice __opcode 4 1)
        let i3l := (BitVec.slice __opcode 3 1)
        let off3 := (BitVec.slice __opcode 0 3)
        (decode_BFMLA_ZA_ZZi_H4xi (real := real) Zm Rv i3h Zn S
          i3l off3))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC11#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 12 12)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 6 4)) == (0b011#3 : (BitVec 3)))))) : Bool) : Bool), 2792, (do
        let Zm := (BitVec.slice __opcode 16 4)
        let Rv := (BitVec.slice __opcode 13 2)
        let i3h :=
          (BitVec.slice __opcode 10 2)
        let Zn := (BitVec.slice __opcode 7 3)
        let S := (BitVec.slice __opcode 4 1)
        let i3l := (BitVec.slice __opcode 3 1)
        let off3 :=
          (BitVec.slice __opcode 0 3)
        (decode_BFMLS_ZA_ZZi_H4xi (real := real) Zm Rv i3h Zn
          S i3l off3))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11000001001#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 16 5)) == (0x588#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 2793, (do
        let size :=
          (BitVec.slice __opcode 22 2)
        let Zm :=
          (BitVec.slice __opcode 17 4)
        let Zdn :=
          (BitVec.slice __opcode 1 4)
        (decode_BFMAX_MZ_ZZW_2x2 (real := real) size Zm
          Zdn))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC12#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 15 5)) == (0b10100001000#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 2794, (do
        let size :=
          (BitVec.slice __opcode 22 2)
        let Zm :=
          (BitVec.slice __opcode 16 4)
        let Zdn :=
          (BitVec.slice __opcode 1 4)
        (decode_BFMAX_MZ_ZZV_2x1 (real := real) size
          Zm Zdn))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11000001001#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 16 5)) == (0x588#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (1#1 : (BitVec 1))))) : Bool) : Bool), 2795, (do
        let size :=
          (BitVec.slice __opcode
            22 2)
        let Zm :=
          (BitVec.slice __opcode
            17 4)
        let Zdn :=
          (BitVec.slice __opcode 1
            4)
        (decode_BFMIN_MZ_ZZW_2x2 (real := real)
          size Zm Zdn))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC12#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 15 5)) == (0b10100001000#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (1#1 : (BitVec 1))))) : Bool) : Bool), 2796, (do
        let size :=
          (BitVec.slice
            __opcode 22 2)
        let Zm :=
          (BitVec.slice
            __opcode 16 4)
        let Zdn :=
          (BitVec.slice
            __opcode 1 4)
        (decode_BFMIN_MZ_ZZV_2x1 (real := real)
          size Zm Zdn))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11000001001#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 13) (Sail.BitVec.extractLsb __opcode 17 5)) == (0b0010111001000#13 : (BitVec 13))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b00#2 : (BitVec 2))))) : Bool) : Bool), 2797, (do
        let size :=
          (BitVec.slice
            __opcode 22 2)
        let Zm :=
          (BitVec.slice
            __opcode 18 3)
        let Zdn :=
          (BitVec.slice
            __opcode 2 3)
        (decode_BFMAX_MZ_ZZW_4x4 (real := real)
          size Zm Zdn))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC12#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 15 5)) == (0b10101001000#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b00#2 : (BitVec 2))))) : Bool) : Bool), 2798, (do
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
        (decode_BFMAX_MZ_ZZV_4x1 (real := real)
          size Zm Zdn))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11000001001#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 13) (Sail.BitVec.extractLsb __opcode 17 5)) == (0b0010111001000#13 : (BitVec 13))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b01#2 : (BitVec 2))))) : Bool) : Bool), 2799, (do
        let size :=
          (BitVec.slice
            __opcode
            22 2)
        let Zm :=
          (BitVec.slice
            __opcode
            18 3)
        let Zdn :=
          (BitVec.slice
            __opcode
            2 3)
        (decode_BFMIN_MZ_ZZW_4x4 (real := real)
          size Zm
          Zdn))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC12#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 15 5)) == (0b10101001000#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b01#2 : (BitVec 2))))) : Bool) : Bool), 2800, (do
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
        (decode_BFMIN_MZ_ZZV_4x1 (real := real)
          size
          Zm
          Zdn))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11000001001#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 16 5)) == (0x589#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 2801, (do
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
        (decode_BFMAXNM_MZ_ZZW_2x2 (real := real)
          size
          Zm
          Zdn))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC12#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 15 5)) == (0b10100001001#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 2802, (do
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
        (decode_BFMAXNM_MZ_ZZV_2x1 (real := real)
          size
          Zm
          Zdn))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11000001001#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 16 5)) == (0x589#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (1#1 : (BitVec 1))))) : Bool) : Bool), 2803, (do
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
        (decode_BFMINNM_MZ_ZZW_2x2 (real := real)
          size
          Zm
          Zdn))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC12#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 15 5)) == (0b10100001001#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (1#1 : (BitVec 1))))) : Bool) : Bool), 2804, (do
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
        (decode_BFMINNM_MZ_ZZV_2x1 (real := real)
          size
          Zm
          Zdn))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11000001001#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 13) (Sail.BitVec.extractLsb __opcode 17 5)) == (0b0010111001001#13 : (BitVec 13))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b00#2 : (BitVec 2))))) : Bool) : Bool), 2805, (do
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
        (decode_BFMAXNM_MZ_ZZW_4x4 (real := real)
          size
          Zm
          Zdn))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC12#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 15 5)) == (0b10101001001#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b00#2 : (BitVec 2))))) : Bool) : Bool), 2806, (do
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
        (decode_BFMAXNM_MZ_ZZV_4x1 (real := real)
          size
          Zm
          Zdn))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11000001001#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 13) (Sail.BitVec.extractLsb __opcode 17 5)) == (0b0010111001001#13 : (BitVec 13))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b01#2 : (BitVec 2))))) : Bool) : Bool), 2807, (do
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
        (decode_BFMINNM_MZ_ZZW_4x4 (real := real)
          size
          Zm
          Zdn))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC12#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 15 5)) == (0b10101001001#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b01#2 : (BitVec 2))))) : Bool) : Bool), 2808, (do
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
        (decode_BFMINNM_MZ_ZZV_4x1 (real := real)
          size
          Zm
          Zdn))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b1100000110100000111000#22 : (BitVec 22))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (0#1 : (BitVec 1)))) : Bool) : Bool), 2809, (do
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
        let L :=
          (BitVec.slice
            __opcode
            0
            1)
        (decode_FCVT_MZ2_Z__ (real := real)
          Zn
          Zd
          L))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b1100000110100000111000#22 : (BitVec 22))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (1#1 : (BitVec 1)))) : Bool) : Bool), 2810, (do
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
        let L :=
          (BitVec.slice
            __opcode
            0
            1)
        (decode_FCVTL_MZ2_Z__ (real := real)
          Zn
          Zd
          L))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11000001001#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b110000#6 : (BitVec 6))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 2811, (do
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
        (decode_BFCLAMP_MZ_ZZ_2 (real := real)
          size
          Zm
          Zn
          Zd))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11000001001#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b110010#6 : (BitVec 6))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b00#2 : (BitVec 2))))) : Bool) : Bool), 2812, (do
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
        (decode_BFCLAMP_MZ_ZZ_4 (real := real)
          size
          Zm
          Zn
          Zd))⟩ ]

end
end IsaWitness.Std.Cycle.RegistryV2.Model
