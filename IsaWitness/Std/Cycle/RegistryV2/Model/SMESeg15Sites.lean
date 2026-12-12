/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Site
public import ArmFull.Fn.M1325

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.exception

def sMESeg15Sites (real : Type) [SailReal real] (__opcode : BitVec 32) : List (Site Bool) := [
    ⟨(((((Sail.BitVec.castWidth (m := 14) (Sail.BitVec.extractLsb __opcode 31 18)) == (0b11000000100111#14 : (BitVec 14))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 15 14)) == (0b10#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b00#2 : (BitVec 2))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 3 2)) == (0b00#2 : (BitVec 2)))))) : Bool) : Bool), 2740, (do
        let i2 := (BitVec.slice __opcode 16 2)
        let size := (BitVec.slice __opcode 12 2)
        let Zn := (BitVec.slice __opcode 5 5)
        let D := (BitVec.slice __opcode 4 1)
        let Zd := (BitVec.slice __opcode 0 2)
        (decode_LUTI2_MZ4_ZTZ_4 i2 size Zn D Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 15) (Sail.BitVec.extractLsb __opcode 31 17)) == (0b110000001001101#15 : (BitVec 15))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 15 14)) == (0b10#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b00#2 : (BitVec 2))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 3 2)) == (0b00#2 : (BitVec 2)))))) : Bool) : Bool), 2741, (do
        let i1 := (BitVec.slice __opcode 16 1)
        let size := (BitVec.slice __opcode 12 2)
        let Zn := (BitVec.slice __opcode 5 5)
        let D := (BitVec.slice __opcode 4 1)
        let Zd := (BitVec.slice __opcode 0 2)
        (decode_LUTI4_MZ4_ZTZ_4 i1 size Zn D Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 16) (Sail.BitVec.extractLsb __opcode 31 16)) == (0xC002#16 : (BitVec 16))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 12 9)) == (0x1#4 : (BitVec 4)))) : Bool) : Bool), 2742, (do
        let size := (BitVec.slice __opcode 22 2)
        let Q := (BitVec.slice __opcode 16 1)
        let V := (BitVec.slice __opcode 15 1)
        let Rs := (BitVec.slice __opcode 13 2)
        let off4 := (BitVec.slice __opcode 5 4)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_MOVAZ_Z_RZA_B size Q V Rs off4 Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 16) (Sail.BitVec.extractLsb __opcode 31 16)) == (0xC042#16 : (BitVec 16))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 12 9)) == (0x1#4 : (BitVec 4)))) : Bool) : Bool), 2743, (do
        let size := (BitVec.slice __opcode 22 2)
        let Q := (BitVec.slice __opcode 16 1)
        let V := (BitVec.slice __opcode 15 1)
        let Rs := (BitVec.slice __opcode 13 2)
        let ZAn := (BitVec.slice __opcode 8 1)
        let off3 := (BitVec.slice __opcode 5 3)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_MOVAZ_Z_RZA_H size Q V Rs ZAn off3 Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 16) (Sail.BitVec.extractLsb __opcode 31 16)) == (0xC082#16 : (BitVec 16))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 12 9)) == (0x1#4 : (BitVec 4)))) : Bool) : Bool), 2744, (do
        let size := (BitVec.slice __opcode 22 2)
        let Q := (BitVec.slice __opcode 16 1)
        let V := (BitVec.slice __opcode 15 1)
        let Rs := (BitVec.slice __opcode 13 2)
        let ZAn := (BitVec.slice __opcode 7 2)
        let off2 := (BitVec.slice __opcode 5 2)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_MOVAZ_Z_RZA_W size Q V Rs ZAn off2 Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 16) (Sail.BitVec.extractLsb __opcode 31 16)) == (0xC0C2#16 : (BitVec 16))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 12 9)) == (0x1#4 : (BitVec 4)))) : Bool) : Bool), 2745, (do
        let size := (BitVec.slice __opcode 22 2)
        let Q := (BitVec.slice __opcode 16 1)
        let V := (BitVec.slice __opcode 15 1)
        let Rs := (BitVec.slice __opcode 13 2)
        let ZAn := (BitVec.slice __opcode 6 3)
        let o1 := (BitVec.slice __opcode 5 1)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_MOVAZ_Z_RZA_D size Q V Rs ZAn o1 Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 16) (Sail.BitVec.extractLsb __opcode 31 16)) == (0xC0C3#16 : (BitVec 16))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 12 9)) == (0x1#4 : (BitVec 4)))) : Bool) : Bool), 2746, (do
        let size := (BitVec.slice __opcode 22 2)
        let Q := (BitVec.slice __opcode 16 1)
        let V := (BitVec.slice __opcode 15 1)
        let Rs := (BitVec.slice __opcode 13 2)
        let ZAn := (BitVec.slice __opcode 5 4)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_MOVAZ_Z_RZA_Q size Q V Rs ZAn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 16) (Sail.BitVec.extractLsb __opcode 31 16)) == (0xC006#16 : (BitVec 16))) && (((Sail.BitVec.castWidth (m := 5) (Sail.BitVec.extractLsb __opcode 12 8)) == (0b00010#5 : (BitVec 5))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 2747, (do
        let size := (BitVec.slice __opcode 22 2)
        let V := (BitVec.slice __opcode 15 1)
        let Rs := (BitVec.slice __opcode 13 2)
        let off3 := (BitVec.slice __opcode 5 3)
        let Zd := (BitVec.slice __opcode 1 4)
        (decode_MOVAZ_MZ2_ZA_B1 size V Rs off3 Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 16) (Sail.BitVec.extractLsb __opcode 31 16)) == (0xC046#16 : (BitVec 16))) && (((Sail.BitVec.castWidth (m := 5) (Sail.BitVec.extractLsb __opcode 12 8)) == (0b00010#5 : (BitVec 5))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 2748, (do
        let size := (BitVec.slice __opcode 22 2)
        let V := (BitVec.slice __opcode 15 1)
        let Rs := (BitVec.slice __opcode 13 2)
        let ZAn := (BitVec.slice __opcode 7 1)
        let off2 := (BitVec.slice __opcode 5 2)
        let Zd := (BitVec.slice __opcode 1 4)
        (decode_MOVAZ_MZ2_ZA_H1 size V Rs ZAn off2 Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 16) (Sail.BitVec.extractLsb __opcode 31 16)) == (0xC086#16 : (BitVec 16))) && (((Sail.BitVec.castWidth (m := 5) (Sail.BitVec.extractLsb __opcode 12 8)) == (0b00010#5 : (BitVec 5))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 2749, (do
        let size := (BitVec.slice __opcode 22 2)
        let V := (BitVec.slice __opcode 15 1)
        let Rs := (BitVec.slice __opcode 13 2)
        let ZAn := (BitVec.slice __opcode 6 2)
        let o1 := (BitVec.slice __opcode 5 1)
        let Zd := (BitVec.slice __opcode 1 4)
        (decode_MOVAZ_MZ2_ZA_W1 size V Rs ZAn o1 Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 16) (Sail.BitVec.extractLsb __opcode 31 16)) == (0xC0C6#16 : (BitVec 16))) && (((Sail.BitVec.castWidth (m := 5) (Sail.BitVec.extractLsb __opcode 12 8)) == (0b00010#5 : (BitVec 5))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 2750, (do
        let size := (BitVec.slice __opcode 22 2)
        let V := (BitVec.slice __opcode 15 1)
        let Rs := (BitVec.slice __opcode 13 2)
        let ZAn := (BitVec.slice __opcode 5 3)
        let Zd := (BitVec.slice __opcode 1 4)
        (decode_MOVAZ_MZ2_ZA_D1 size V Rs ZAn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 16) (Sail.BitVec.extractLsb __opcode 31 16)) == (0xC006#16 : (BitVec 16))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 12 7)) == (0b001100#6 : (BitVec 6))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b00#2 : (BitVec 2))))) : Bool) : Bool), 2751, (do
        let size := (BitVec.slice __opcode 22 2)
        let V := (BitVec.slice __opcode 15 1)
        let Rs := (BitVec.slice __opcode 13 2)
        let off2 := (BitVec.slice __opcode 5 2)
        let Zd := (BitVec.slice __opcode 2 3)
        (decode_MOVAZ_MZ4_ZA_B1 size V Rs off2 Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 16) (Sail.BitVec.extractLsb __opcode 31 16)) == (0xC046#16 : (BitVec 16))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 12 7)) == (0b001100#6 : (BitVec 6))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b00#2 : (BitVec 2))))) : Bool) : Bool), 2752, (do
        let size := (BitVec.slice __opcode 22 2)
        let V := (BitVec.slice __opcode 15 1)
        let Rs := (BitVec.slice __opcode 13 2)
        let ZAn := (BitVec.slice __opcode 6 1)
        let o1 := (BitVec.slice __opcode 5 1)
        let Zd := (BitVec.slice __opcode 2 3)
        (decode_MOVAZ_MZ4_ZA_H1 size V Rs ZAn o1 Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 16) (Sail.BitVec.extractLsb __opcode 31 16)) == (0xC086#16 : (BitVec 16))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 12 7)) == (0b001100#6 : (BitVec 6))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b00#2 : (BitVec 2))))) : Bool) : Bool), 2753, (do
        let size := (BitVec.slice __opcode 22 2)
        let V := (BitVec.slice __opcode 15 1)
        let Rs := (BitVec.slice __opcode 13 2)
        let ZAn := (BitVec.slice __opcode 5 2)
        let Zd := (BitVec.slice __opcode 2 3)
        (decode_MOVAZ_MZ4_ZA_W1 size V Rs ZAn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 16) (Sail.BitVec.extractLsb __opcode 31 16)) == (0xC0C6#16 : (BitVec 16))) && (((Sail.BitVec.castWidth (m := 5) (Sail.BitVec.extractLsb __opcode 12 8)) == (0b00110#5 : (BitVec 5))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b00#2 : (BitVec 2))))) : Bool) : Bool), 2754, (do
        let size :=
          (BitVec.slice __opcode 22 2)
        let V := (BitVec.slice __opcode 15 1)
        let Rs := (BitVec.slice __opcode 13 2)
        let ZAn := (BitVec.slice __opcode 5 3)
        let Zd := (BitVec.slice __opcode 2 3)
        (decode_MOVAZ_MZ4_ZA_D1 size V Rs ZAn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 17) (Sail.BitVec.extractLsb __opcode 31 15)) == (0b11000000000001100#17 : (BitVec 17))) && (((Sail.BitVec.castWidth (m := 5) (Sail.BitVec.extractLsb __opcode 12 8)) == (0b01010#5 : (BitVec 5))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 2755, (do
        let Rv :=
          (BitVec.slice __opcode 13 2)
        let off3 :=
          (BitVec.slice __opcode 5 3)
        let Zd :=
          (BitVec.slice __opcode 1 4)
        (decode_MOVAZ_MZ_ZA2_1 Rv off3 Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 17) (Sail.BitVec.extractLsb __opcode 31 15)) == (0b11000000000001100#17 : (BitVec 17))) && (((Sail.BitVec.castWidth (m := 5) (Sail.BitVec.extractLsb __opcode 12 8)) == (0b01110#5 : (BitVec 5))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b00#2 : (BitVec 2))))) : Bool) : Bool), 2756, (do
        let Rv :=
          (BitVec.slice __opcode 13 2)
        let off3 :=
          (BitVec.slice __opcode 5 3)
        let Zd :=
          (BitVec.slice __opcode 2 3)
        (decode_MOVAZ_MZ_ZA4_1 Rv off3
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10000001100#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 4 1)) == (0x4#4 : (BitVec 4)))) : Bool) : Bool), 2757, (do
        let Zm :=
          (BitVec.slice __opcode
            16 5)
        let Pm :=
          (BitVec.slice __opcode
            13 3)
        let Pn :=
          (BitVec.slice __opcode
            10 3)
        let Zn :=
          (BitVec.slice __opcode 5
            5)
        let S :=
          (BitVec.slice __opcode 4
            1)
        let ZAda :=
          (BitVec.slice __opcode 0
            1)
        (decode_FMOPA_ZA_PP_ZZ_16 (real := real)
          Zm Pm Pn Zn S ZAda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10000001100#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 4 1)) == (0xC#4 : (BitVec 4)))) : Bool) : Bool), 2758, (do
        let Zm :=
          (BitVec.slice
            __opcode 16 5)
        let Pm :=
          (BitVec.slice
            __opcode 13 3)
        let Pn :=
          (BitVec.slice
            __opcode 10 3)
        let Zn :=
          (BitVec.slice
            __opcode 5 5)
        let S :=
          (BitVec.slice
            __opcode 4 1)
        let ZAda :=
          (BitVec.slice
            __opcode 0 1)
        (decode_FMOPS_ZA_PP_ZZ_16 (real := real)
          Zm Pm Pn Zn S ZAda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10000001101#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 4 1)) == (0x4#4 : (BitVec 4)))) : Bool) : Bool), 2759, (do
        let Zm :=
          (BitVec.slice
            __opcode 16 5)
        let Pm :=
          (BitVec.slice
            __opcode 13 3)
        let Pn :=
          (BitVec.slice
            __opcode 10 3)
        let Zn :=
          (BitVec.slice
            __opcode 5 5)
        let S :=
          (BitVec.slice
            __opcode 4 1)
        let ZAda :=
          (BitVec.slice
            __opcode 0 1)
        (decode_BFMOPA_ZA_PP_ZZ_16 (real := real)
          Zm Pm Pn Zn S
          ZAda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10000001101#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 4 1)) == (0xC#4 : (BitVec 4)))) : Bool) : Bool), 2760, (do
        let Zm :=
          (BitVec.slice
            __opcode
            16 5)
        let Pm :=
          (BitVec.slice
            __opcode
            13 3)
        let Pn :=
          (BitVec.slice
            __opcode
            10 3)
        let Zn :=
          (BitVec.slice
            __opcode 5
            5)
        let S :=
          (BitVec.slice
            __opcode 4
            1)
        let ZAda :=
          (BitVec.slice
            __opcode 0
            1)
        (decode_BFMOPS_ZA_PP_ZZ_16 (real := real)
          Zm Pm Pn Zn
          S ZAda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 17) (Sail.BitVec.extractLsb __opcode 31 15)) == (0b11000001101001000#17 : (BitVec 17))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b111#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 5 3)) == (0b000#3 : (BitVec 3))))) : Bool) : Bool), 2761, (do
        let sz :=
          (BitVec.slice
            __opcode
            22 1)
        let Rv :=
          (BitVec.slice
            __opcode
            13 2)
        let Zm :=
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
        (decode_FADD_ZA_ZW_2x2_16 (real := real)
          sz Rv Zm
          S off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 17) (Sail.BitVec.extractLsb __opcode 31 15)) == (0b11000001101001000#17 : (BitVec 17))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b111#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 5 3)) == (0b001#3 : (BitVec 3))))) : Bool) : Bool), 2762, (do
        let sz :=
          (BitVec.slice
            __opcode
            22
            1)
        let Rv :=
          (BitVec.slice
            __opcode
            13
            2)
        let Zm :=
          (BitVec.slice
            __opcode
            6
            4)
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
        (decode_FSUB_ZA_ZW_2x2_16 (real := real)
          sz
          Rv
          Zm S
          off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 17) (Sail.BitVec.extractLsb __opcode 31 15)) == (0b11000001111001000#17 : (BitVec 17))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b111#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 5 3)) == (0b000#3 : (BitVec 3))))) : Bool) : Bool), 2763, (do
        let sz :=
          (BitVec.slice
            __opcode
            22
            1)
        let Rv :=
          (BitVec.slice
            __opcode
            13
            2)
        let Zm :=
          (BitVec.slice
            __opcode
            6
            4)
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
        (decode_BFADD_ZA_ZW_2x2_16 (real := real)
          sz
          Rv
          Zm
          S
          off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 17) (Sail.BitVec.extractLsb __opcode 31 15)) == (0b11000001111001000#17 : (BitVec 17))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b111#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 5 3)) == (0b001#3 : (BitVec 3))))) : Bool) : Bool), 2764, (do
        let sz :=
          (BitVec.slice
            __opcode
            22
            1)
        let Rv :=
          (BitVec.slice
            __opcode
            13
            2)
        let Zm :=
          (BitVec.slice
            __opcode
            6
            4)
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
        (decode_BFSUB_ZA_ZW_2x2_16 (real := real)
          sz
          Rv
          Zm
          S
          off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 17) (Sail.BitVec.extractLsb __opcode 31 15)) == (0b11000001101001010#17 : (BitVec 17))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b111#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 6 3)) == (0x0#4 : (BitVec 4))))) : Bool) : Bool), 2765, (do
        let sz :=
          (BitVec.slice
            __opcode
            22
            1)
        let Rv :=
          (BitVec.slice
            __opcode
            13
            2)
        let Zm :=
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
        (decode_FADD_ZA_ZW_4x4_16 (real := real)
          sz
          Rv
          Zm
          S
          off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 17) (Sail.BitVec.extractLsb __opcode 31 15)) == (0b11000001101001010#17 : (BitVec 17))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b111#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 6 3)) == (0x1#4 : (BitVec 4))))) : Bool) : Bool), 2766, (do
        let sz :=
          (BitVec.slice
            __opcode
            22
            1)
        let Rv :=
          (BitVec.slice
            __opcode
            13
            2)
        let Zm :=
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
        (decode_FSUB_ZA_ZW_4x4_16 (real := real)
          sz
          Rv
          Zm
          S
          off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 17) (Sail.BitVec.extractLsb __opcode 31 15)) == (0b11000001111001010#17 : (BitVec 17))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b111#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 6 3)) == (0x0#4 : (BitVec 4))))) : Bool) : Bool), 2767, (do
        let sz :=
          (BitVec.slice
            __opcode
            22
            1)
        let Rv :=
          (BitVec.slice
            __opcode
            13
            2)
        let Zm :=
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
        (decode_BFADD_ZA_ZW_4x4_16 (real := real)
          sz
          Rv
          Zm
          S
          off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 17) (Sail.BitVec.extractLsb __opcode 31 15)) == (0b11000001111001010#17 : (BitVec 17))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b111#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 6 3)) == (0x1#4 : (BitVec 4))))) : Bool) : Bool), 2768, (do
        let sz :=
          (BitVec.slice
            __opcode
            22
            1)
        let Rv :=
          (BitVec.slice
            __opcode
            13
            2)
        let Zm :=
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
        (decode_BFSUB_ZA_ZW_4x4_16 (real := real)
          sz
          Rv
          Zm
          S
          off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11000001101#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 16 15)) == (0b00#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b100#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 5 3)) == (0b001#3 : (BitVec 3)))))) : Bool) : Bool), 2769, (do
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
        (decode_FMLA_ZA_ZZW_2x2_16 (real := real)
          sz
          Zm
          Rv
          Zn
          S
          off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11000001101#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 16 15)) == (0b00#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b100#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 5 3)) == (0b011#3 : (BitVec 3)))))) : Bool) : Bool), 2770, (do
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
        (decode_FMLS_ZA_ZZW_2x2_16 (real := real)
          sz
          Zm
          Rv
          Zn
          S
          off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11000001111#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 16 15)) == (0b00#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b100#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 5 3)) == (0b001#3 : (BitVec 3)))))) : Bool) : Bool), 2771, (do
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
        (decode_BFMLA_ZA_ZZW_2x2_16 (real := real)
          sz
          Zm
          Rv
          Zn
          S
          off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11000001111#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 16 15)) == (0b00#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b100#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 5 3)) == (0b011#3 : (BitVec 3)))))) : Bool) : Bool), 2772, (do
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
        (decode_BFMLS_ZA_ZZW_2x2_16 (real := real)
          sz
          Zm
          Rv
          Zn
          S
          off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC12#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b111#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 4 3)) == (0b00#2 : (BitVec 2)))))) : Bool) : Bool), 2773, (do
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
        (decode_FMLA_ZA_ZZV_2x1_16 (real := real)
          sz
          Zm
          Rv
          Zn
          S
          off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC12#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b111#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 4 3)) == (0b01#2 : (BitVec 2)))))) : Bool) : Bool), 2774, (do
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
        (decode_FMLS_ZA_ZZV_2x1_16 (real := real)
          sz
          Zm
          Rv
          Zn
          S
          off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC16#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b111#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 4 3)) == (0b00#2 : (BitVec 2)))))) : Bool) : Bool), 2775, (do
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
        (decode_BFMLA_ZA_ZZV_2x1_16 (real := real)
          sz
          Zm
          Rv
          Zn
          S
          off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC16#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b111#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 4 3)) == (0b01#2 : (BitVec 2)))))) : Bool) : Bool), 2776, (do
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
        (decode_BFMLS_ZA_ZZV_2x1_16 (real := real)
          sz
          Zm
          Rv
          Zn
          S
          off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11000001101#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 17 15)) == (0b010#3 : (BitVec 3))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b100#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 6 3)) == (0x1#4 : (BitVec 4)))))) : Bool) : Bool), 2777, (do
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
            4
            1)
        let off3 :=
          (BitVec.slice
            __opcode
            0
            3)
        (decode_FMLA_ZA_ZZW_4x4_16 (real := real)
          sz
          Zm
          Rv
          Zn
          S
          off3)
        (pure false))⟩ ]

end
end IsaWitness.Std.Cycle.RegistryV2.Model
