/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Site
public import ArmFull.Fn.M1232

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.exception

def sMESeg8Sites (real : Type) [SailReal real] (__opcode : BitVec 32) : List (Site Bool) := [
    ⟨(((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b1100000100100010111000#22 : (BitVec 22))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 5 5)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 2487, (do
        let Zn := (BitVec.slice __opcode 6 4)
        let U := (BitVec.slice __opcode 5 1)
        let Zd := (BitVec.slice __opcode 1 4)
        (decode_SCVTF_MZ_Z_2 (real := real) Zn U Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b1100000100110010111000#22 : (BitVec 22))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 6 5)) == (0b00#2 : (BitVec 2))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b00#2 : (BitVec 2))))) : Bool) : Bool), 2488, (do
        let Zn := (BitVec.slice __opcode 7 3)
        let U := (BitVec.slice __opcode 5 1)
        let Zd := (BitVec.slice __opcode 2 3)
        (decode_SCVTF_MZ_Z_4 (real := real) Zn U Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b1100000110101100111000#22 : (BitVec 22))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 5 5)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 2489, (do
        let size := (BitVec.slice __opcode 22 2)
        let Zn := (BitVec.slice __opcode 6 4)
        let Zd := (BitVec.slice __opcode 1 4)
        (decode_FRINTA_MZ_Z_2 (real := real) size Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b1100000110101010111000#22 : (BitVec 22))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 5 5)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 2490, (do
        let size := (BitVec.slice __opcode 22 2)
        let Zn := (BitVec.slice __opcode 6 4)
        let Zd := (BitVec.slice __opcode 1 4)
        (decode_FRINTM_MZ_Z_2 (real := real) size Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b1100000110101000111000#22 : (BitVec 22))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 5 5)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 2491, (do
        let size := (BitVec.slice __opcode 22 2)
        let Zn := (BitVec.slice __opcode 6 4)
        let Zd := (BitVec.slice __opcode 1 4)
        (decode_FRINTN_MZ_Z_2 (real := real) size Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b1100000110101001111000#22 : (BitVec 22))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 5 5)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 2492, (do
        let size := (BitVec.slice __opcode 22 2)
        let Zn := (BitVec.slice __opcode 6 4)
        let Zd := (BitVec.slice __opcode 1 4)
        (decode_FRINTP_MZ_Z_2 (real := real) size Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b1100000110111100111000#22 : (BitVec 22))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 6 5)) == (0b00#2 : (BitVec 2))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b00#2 : (BitVec 2))))) : Bool) : Bool), 2493, (do
        let size := (BitVec.slice __opcode 22 2)
        let Zn := (BitVec.slice __opcode 7 3)
        let Zd := (BitVec.slice __opcode 2 3)
        (decode_FRINTA_MZ_Z_4 (real := real) size Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b1100000110111010111000#22 : (BitVec 22))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 6 5)) == (0b00#2 : (BitVec 2))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b00#2 : (BitVec 2))))) : Bool) : Bool), 2494, (do
        let size := (BitVec.slice __opcode 22 2)
        let Zn := (BitVec.slice __opcode 7 3)
        let Zd := (BitVec.slice __opcode 2 3)
        (decode_FRINTM_MZ_Z_4 (real := real) size Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b1100000110111000111000#22 : (BitVec 22))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 6 5)) == (0b00#2 : (BitVec 2))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b00#2 : (BitVec 2))))) : Bool) : Bool), 2495, (do
        let size := (BitVec.slice __opcode 22 2)
        let Zn := (BitVec.slice __opcode 7 3)
        let Zd := (BitVec.slice __opcode 2 3)
        (decode_FRINTN_MZ_Z_4 (real := real) size Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b1100000110111001111000#22 : (BitVec 22))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 6 5)) == (0b00#2 : (BitVec 2))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b00#2 : (BitVec 2))))) : Bool) : Bool), 2496, (do
        let size := (BitVec.slice __opcode 22 2)
        let Zn := (BitVec.slice __opcode 7 3)
        let Zd := (BitVec.slice __opcode 2 3)
        (decode_FRINTP_MZ_Z_4 (real := real) size Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b110000011#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 21 15)) == (0b1000000#7 : (BitVec 7))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b111#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 5 3)) == (0b010#3 : (BitVec 3)))))) : Bool) : Bool), 2497, (do
        let sz := (BitVec.slice __opcode 22 1)
        let Rv := (BitVec.slice __opcode 13 2)
        let Zm := (BitVec.slice __opcode 6 4)
        let S := (BitVec.slice __opcode 3 1)
        let off3 := (BitVec.slice __opcode 0 3)
        (decode_ADD_ZA_ZW_2x2 sz Rv Zm S off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b110000011#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 21 15)) == (0b1000000#7 : (BitVec 7))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b111#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 5 3)) == (0b011#3 : (BitVec 3)))))) : Bool) : Bool), 2498, (do
        let sz := (BitVec.slice __opcode 22 1)
        let Rv := (BitVec.slice __opcode 13 2)
        let Zm := (BitVec.slice __opcode 6 4)
        let S := (BitVec.slice __opcode 3 1)
        let off3 := (BitVec.slice __opcode 0 3)
        (decode_SUB_ZA_ZW_2x2 sz Rv Zm S off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b110000011#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 21 15)) == (0b1000010#7 : (BitVec 7))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b111#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 6 3)) == (0x2#4 : (BitVec 4)))))) : Bool) : Bool), 2499, (do
        let sz := (BitVec.slice __opcode 22 1)
        let Rv := (BitVec.slice __opcode 13 2)
        let Zm := (BitVec.slice __opcode 7 3)
        let S := (BitVec.slice __opcode 3 1)
        let off3 := (BitVec.slice __opcode 0 3)
        (decode_ADD_ZA_ZW_4x4 sz Rv Zm S off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b110000011#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 21 15)) == (0b1000010#7 : (BitVec 7))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b111#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 6 3)) == (0x3#4 : (BitVec 4)))))) : Bool) : Bool), 2500, (do
        let sz := (BitVec.slice __opcode 22 1)
        let Rv := (BitVec.slice __opcode 13 2)
        let Zm := (BitVec.slice __opcode 7 3)
        let S := (BitVec.slice __opcode 3 1)
        let off3 := (BitVec.slice __opcode 0 3)
        (decode_SUB_ZA_ZW_4x4 sz Rv Zm S off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b110000011#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 16 15)) == (0b00#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b110#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 5 3)) == (0b010#3 : (BitVec 3))))))) : Bool) : Bool), 2501, (do
        let sz := (BitVec.slice __opcode 22 1)
        let Zm := (BitVec.slice __opcode 17 4)
        let Rv := (BitVec.slice __opcode 13 2)
        let Zn := (BitVec.slice __opcode 6 4)
        let S := (BitVec.slice __opcode 3 1)
        let off3 :=
          (BitVec.slice __opcode 0 3)
        (decode_ADD_ZA_ZZW_2x2 sz Zm Rv Zn S
          off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b110000011#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 16 15)) == (0b00#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b110#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 5 3)) == (0b011#3 : (BitVec 3))))))) : Bool) : Bool), 2502, (do
        let sz :=
          (BitVec.slice __opcode 22 1)
        let Zm :=
          (BitVec.slice __opcode 17 4)
        let Rv :=
          (BitVec.slice __opcode 13 2)
        let Zn :=
          (BitVec.slice __opcode 6 4)
        let S :=
          (BitVec.slice __opcode 3 1)
        let off3 :=
          (BitVec.slice __opcode 0 3)
        (decode_SUB_ZA_ZZW_2x2 sz Zm Rv Zn
          S off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b110000010#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 21 20)) == (0b10#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b110#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 4 3)) == (0b10#2 : (BitVec 2))))))) : Bool) : Bool), 2503, (do
        let sz :=
          (BitVec.slice __opcode 22 1)
        let Zm :=
          (BitVec.slice __opcode 16 4)
        let Rv :=
          (BitVec.slice __opcode 13 2)
        let Zn :=
          (BitVec.slice __opcode 5 5)
        let S :=
          (BitVec.slice __opcode 3 1)
        let off3 :=
          (BitVec.slice __opcode 0 3)
        (decode_ADD_ZA_ZZV_2x1 sz Zm
          Rv Zn S off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b110000010#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 21 20)) == (0b10#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b110#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 4 3)) == (0b11#2 : (BitVec 2))))))) : Bool) : Bool), 2504, (do
        let sz :=
          (BitVec.slice __opcode
            22 1)
        let Zm :=
          (BitVec.slice __opcode
            16 4)
        let Rv :=
          (BitVec.slice __opcode
            13 2)
        let Zn :=
          (BitVec.slice __opcode 5
            5)
        let S :=
          (BitVec.slice __opcode 3
            1)
        let off3 :=
          (BitVec.slice __opcode 0
            3)
        (decode_SUB_ZA_ZZV_2x1 sz
          Zm Rv Zn S off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b110000011#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 17 15)) == (0b010#3 : (BitVec 3))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b110#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 6 3)) == (0x2#4 : (BitVec 4))))))) : Bool) : Bool), 2505, (do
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
        let S :=
          (BitVec.slice
            __opcode 3 1)
        let off3 :=
          (BitVec.slice
            __opcode 0 3)
        (decode_ADD_ZA_ZZW_4x4
          sz Zm Rv Zn S off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b110000011#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 17 15)) == (0b010#3 : (BitVec 3))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b110#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 6 3)) == (0x3#4 : (BitVec 4))))))) : Bool) : Bool), 2506, (do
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
        let S :=
          (BitVec.slice
            __opcode 3 1)
        let off3 :=
          (BitVec.slice
            __opcode 0 3)
        (decode_SUB_ZA_ZZW_4x4
          sz Zm Rv Zn S
          off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b110000010#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 21 20)) == (0b11#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b110#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 4 3)) == (0b10#2 : (BitVec 2))))))) : Bool) : Bool), 2507, (do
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
        let S :=
          (BitVec.slice
            __opcode 3
            1)
        let off3 :=
          (BitVec.slice
            __opcode 0
            3)
        (decode_ADD_ZA_ZZV_4x1
          sz Zm Rv Zn
          S off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b110000010#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 21 20)) == (0b11#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b110#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 4 3)) == (0b11#2 : (BitVec 2))))))) : Bool) : Bool), 2508, (do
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
        let S :=
          (BitVec.slice
            __opcode
            3 1)
        let off3 :=
          (BitVec.slice
            __opcode
            0 3)
        (decode_SUB_ZA_ZZV_4x1
          sz Zm Rv
          Zn S
          off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b110000011#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 16 15)) == (0b00#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b101#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 5 3)) == (0b010#3 : (BitVec 3))))))) : Bool) : Bool), 2509, (do
        let sz :=
          (BitVec.slice
            __opcode
            22
            1)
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
        let off3 :=
          (BitVec.slice
            __opcode
            0
            3)
        (decode_UDOT_ZA_ZZW_2x2
          sz
          Zm
          Rv
          Zn U
          off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b110000011#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 16 15)) == (0b00#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b101#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 5 3)) == (0b000#3 : (BitVec 3))))))) : Bool) : Bool), 2510, (do
        let sz :=
          (BitVec.slice
            __opcode
            22
            1)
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
        let off3 :=
          (BitVec.slice
            __opcode
            0
            3)
        (decode_SDOT_ZA_ZZW_2x2
          sz
          Zm
          Rv
          Zn
          U
          off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11000001101#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 16 15)) == (0b00#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b101#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 5 3)) == (0b001#3 : (BitVec 3)))))) : Bool) : Bool), 2511, (do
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
        let off3 :=
          (BitVec.slice
            __opcode
            0
            3)
        (decode_USDOT_ZA_ZZW_S2x2
          Zm
          Rv
          Zn
          off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b110000010#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 21 20)) == (0b10#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b101#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 4 3)) == (0b10#2 : (BitVec 2))))))) : Bool) : Bool), 2512, (do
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
        let off3 :=
          (BitVec.slice
            __opcode
            0
            3)
        (decode_UDOT_ZA_ZZV_2x1
          sz
          Zm
          Rv
          Zn
          U
          off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b110000010#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 21 20)) == (0b10#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b101#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 4 3)) == (0b00#2 : (BitVec 2))))))) : Bool) : Bool), 2513, (do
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
        let off3 :=
          (BitVec.slice
            __opcode
            0
            3)
        (decode_SDOT_ZA_ZZV_2x1
          sz
          Zm
          Rv
          Zn
          U
          off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC12#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b101#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 4 3)) == (0b01#2 : (BitVec 2)))))) : Bool) : Bool), 2514, (do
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
        (decode_USDOT_ZA_ZZV_S2x1
          Zm
          Rv
          Zn
          U
          off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC12#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b101#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 4 3)) == (0b11#2 : (BitVec 2)))))) : Bool) : Bool), 2515, (do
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
        (decode_SUDOT_ZA_ZZV_S2x1
          Zm
          Rv
          Zn
          U
          off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b110000011#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 17 15)) == (0b010#3 : (BitVec 3))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b101#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 6 3)) == (0x2#4 : (BitVec 4))))))) : Bool) : Bool), 2516, (do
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
        (decode_UDOT_ZA_ZZW_4x4
          sz
          Zm
          Rv
          Zn
          U
          off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b110000011#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 17 15)) == (0b010#3 : (BitVec 3))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b101#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 6 3)) == (0x0#4 : (BitVec 4))))))) : Bool) : Bool), 2517, (do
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
        (decode_SDOT_ZA_ZZW_4x4
          sz
          Zm
          Rv
          Zn
          U
          off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11000001101#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 17 15)) == (0b010#3 : (BitVec 3))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b101#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 6 3)) == (0x1#4 : (BitVec 4)))))) : Bool) : Bool), 2518, (do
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
        let off3 :=
          (BitVec.slice
            __opcode
            0
            3)
        (decode_USDOT_ZA_ZZW_S4x4
          Zm
          Rv
          Zn
          off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b110000010#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 21 20)) == (0b11#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b101#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 4 3)) == (0b10#2 : (BitVec 2))))))) : Bool) : Bool), 2519, (do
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
        let off3 :=
          (BitVec.slice
            __opcode
            0
            3)
        (decode_UDOT_ZA_ZZV_4x1
          sz
          Zm
          Rv
          Zn
          U
          off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b110000010#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 21 20)) == (0b11#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b101#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 4 3)) == (0b00#2 : (BitVec 2))))))) : Bool) : Bool), 2520, (do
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
        let off3 :=
          (BitVec.slice
            __opcode
            0
            3)
        (decode_SDOT_ZA_ZZV_4x1
          sz
          Zm
          Rv
          Zn
          U
          off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC13#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b101#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 4 3)) == (0b01#2 : (BitVec 2)))))) : Bool) : Bool), 2521, (do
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
        (decode_USDOT_ZA_ZZV_S4x1
          Zm
          Rv
          Zn
          U
          off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC13#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b101#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 4 3)) == (0b11#2 : (BitVec 2)))))) : Bool) : Bool), 2522, (do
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
        (decode_SUDOT_ZA_ZZV_S4x1
          Zm
          Rv
          Zn
          U
          off3)
        (pure false))⟩ ]

end
end IsaWitness.Std.Cycle.RegistryV2.Model
