/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Site
public import ArmFull.Fn.M1489

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.exception

def sMESeg3Sites (__opcode : BitVec 32) : List (Site Bool) := [
    ⟨(((((Sail.BitVec.castWidth (m := 16) (Sail.BitVec.extractLsb __opcode 31 16)) == (0xC090#16 : (BitVec 16))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 4 2)) == (0b000#3 : (BitVec 3)))) : Bool) : Bool), 2304, (do
        let V := (BitVec.slice __opcode 16 1)
        let Pm := (BitVec.slice __opcode 13 3)
        let Pn := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let ZAda := (BitVec.slice __opcode 0 2)
        (decode_ADDHA_ZA_PP_Z_32 V Pm Pn Zn ZAda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 16) (Sail.BitVec.extractLsb __opcode 31 16)) == (0xC0D0#16 : (BitVec 16))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 4 3)) == (0b00#2 : (BitVec 2)))) : Bool) : Bool), 2305, (do
        let V := (BitVec.slice __opcode 16 1)
        let Pm := (BitVec.slice __opcode 13 3)
        let Pn := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let ZAda := (BitVec.slice __opcode 0 3)
        (decode_ADDHA_ZA_PP_Z_64 V Pm Pn Zn ZAda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 16) (Sail.BitVec.extractLsb __opcode 31 16)) == (0xC091#16 : (BitVec 16))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 4 2)) == (0b000#3 : (BitVec 3)))) : Bool) : Bool), 2306, (do
        let V := (BitVec.slice __opcode 16 1)
        let Pm := (BitVec.slice __opcode 13 3)
        let Pn := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let ZAda := (BitVec.slice __opcode 0 2)
        (decode_ADDVA_ZA_PP_Z_32 V Pm Pn Zn ZAda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 16) (Sail.BitVec.extractLsb __opcode 31 16)) == (0xC0D1#16 : (BitVec 16))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 4 3)) == (0b00#2 : (BitVec 2)))) : Bool) : Bool), 2307, (do
        let V := (BitVec.slice __opcode 16 1)
        let Pm := (BitVec.slice __opcode 13 3)
        let Pn := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let ZAda := (BitVec.slice __opcode 0 3)
        (decode_ADDVA_ZA_PP_Z_64 V Pm Pn Zn ZAda)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 24) (Sail.BitVec.extractLsb __opcode 31 8)) == (0xC00800#24 : (BitVec 24))) : Bool) : Bool), 2308, (do
        let imm8 := (BitVec.slice __opcode 0 8)
        (decode_ZERO_ZA_I__ imm8)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 16) (Sail.BitVec.extractLsb __opcode 31 16)) == (0xC004#16 : (BitVec 16))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b000#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 5 3)) == (0b000#3 : (BitVec 3))))) : Bool) : Bool), 2309, (do
        let size := (BitVec.slice __opcode 22 2)
        let V := (BitVec.slice __opcode 15 1)
        let Rs := (BitVec.slice __opcode 13 2)
        let Zn := (BitVec.slice __opcode 6 4)
        let off3 := (BitVec.slice __opcode 0 3)
        (decode_MOVA_ZA2_Z_B1 size V Rs Zn off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 16) (Sail.BitVec.extractLsb __opcode 31 16)) == (0xC044#16 : (BitVec 16))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b000#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 5 3)) == (0b000#3 : (BitVec 3))))) : Bool) : Bool), 2310, (do
        let size := (BitVec.slice __opcode 22 2)
        let V := (BitVec.slice __opcode 15 1)
        let Rs := (BitVec.slice __opcode 13 2)
        let Zn := (BitVec.slice __opcode 6 4)
        let ZAd := (BitVec.slice __opcode 2 1)
        let off2 := (BitVec.slice __opcode 0 2)
        (decode_MOVA_ZA2_Z_H1 size V Rs Zn ZAd off2)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 16) (Sail.BitVec.extractLsb __opcode 31 16)) == (0xC084#16 : (BitVec 16))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b000#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 5 3)) == (0b000#3 : (BitVec 3))))) : Bool) : Bool), 2311, (do
        let size := (BitVec.slice __opcode 22 2)
        let V := (BitVec.slice __opcode 15 1)
        let Rs := (BitVec.slice __opcode 13 2)
        let Zn := (BitVec.slice __opcode 6 4)
        let ZAd := (BitVec.slice __opcode 1 2)
        let o1 := (BitVec.slice __opcode 0 1)
        (decode_MOVA_ZA2_Z_W1 size V Rs Zn ZAd o1)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 16) (Sail.BitVec.extractLsb __opcode 31 16)) == (0xC0C4#16 : (BitVec 16))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b000#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 5 3)) == (0b000#3 : (BitVec 3))))) : Bool) : Bool), 2312, (do
        let size := (BitVec.slice __opcode 22 2)
        let V := (BitVec.slice __opcode 15 1)
        let Rs := (BitVec.slice __opcode 13 2)
        let Zn := (BitVec.slice __opcode 6 4)
        let ZAd := (BitVec.slice __opcode 0 3)
        (decode_MOVA_ZA2_Z_D1 size V Rs Zn ZAd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 16) (Sail.BitVec.extractLsb __opcode 31 16)) == (0xC004#16 : (BitVec 16))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b001#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 5) (Sail.BitVec.extractLsb __opcode 6 2)) == (0b00000#5 : (BitVec 5))))) : Bool) : Bool), 2313, (do
        let size := (BitVec.slice __opcode 22 2)
        let V := (BitVec.slice __opcode 15 1)
        let Rs := (BitVec.slice __opcode 13 2)
        let Zn := (BitVec.slice __opcode 7 3)
        let off2 := (BitVec.slice __opcode 0 2)
        (decode_MOVA_ZA4_Z_B1 size V Rs Zn off2)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 16) (Sail.BitVec.extractLsb __opcode 31 16)) == (0xC044#16 : (BitVec 16))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b001#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 5) (Sail.BitVec.extractLsb __opcode 6 2)) == (0b00000#5 : (BitVec 5))))) : Bool) : Bool), 2314, (do
        let size := (BitVec.slice __opcode 22 2)
        let V := (BitVec.slice __opcode 15 1)
        let Rs := (BitVec.slice __opcode 13 2)
        let Zn := (BitVec.slice __opcode 7 3)
        let ZAd := (BitVec.slice __opcode 1 1)
        let o1 := (BitVec.slice __opcode 0 1)
        (decode_MOVA_ZA4_Z_H1 size V Rs Zn ZAd o1)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 16) (Sail.BitVec.extractLsb __opcode 31 16)) == (0xC084#16 : (BitVec 16))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b001#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 5) (Sail.BitVec.extractLsb __opcode 6 2)) == (0b00000#5 : (BitVec 5))))) : Bool) : Bool), 2315, (do
        let size := (BitVec.slice __opcode 22 2)
        let V := (BitVec.slice __opcode 15 1)
        let Rs := (BitVec.slice __opcode 13 2)
        let Zn := (BitVec.slice __opcode 7 3)
        let ZAd := (BitVec.slice __opcode 0 2)
        (decode_MOVA_ZA4_Z_W1 size V Rs Zn ZAd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 16) (Sail.BitVec.extractLsb __opcode 31 16)) == (0xC0C4#16 : (BitVec 16))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b001#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 6 3)) == (0x0#4 : (BitVec 4))))) : Bool) : Bool), 2316, (do
        let size := (BitVec.slice __opcode 22 2)
        let V := (BitVec.slice __opcode 15 1)
        let Rs := (BitVec.slice __opcode 13 2)
        let Zn := (BitVec.slice __opcode 7 3)
        let ZAd := (BitVec.slice __opcode 0 3)
        (decode_MOVA_ZA4_Z_D1 size V Rs Zn ZAd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 17) (Sail.BitVec.extractLsb __opcode 31 15)) == (0b11000000000001000#17 : (BitVec 17))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b010#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 5 3)) == (0b000#3 : (BitVec 3))))) : Bool) : Bool), 2317, (do
        let Rv := (BitVec.slice __opcode 13 2)
        let Zn := (BitVec.slice __opcode 6 4)
        let off3 := (BitVec.slice __opcode 0 3)
        (decode_MOVA_ZA_MZ2_1 Rv Zn off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 17) (Sail.BitVec.extractLsb __opcode 31 15)) == (0b11000000000001000#17 : (BitVec 17))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b011#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 6 3)) == (0x0#4 : (BitVec 4))))) : Bool) : Bool), 2318, (do
        let Rv := (BitVec.slice __opcode 13 2)
        let Zn := (BitVec.slice __opcode 7 3)
        let off3 :=
          (BitVec.slice __opcode 0 3)
        (decode_MOVA_ZA_MZ4_1 Rv Zn off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 16) (Sail.BitVec.extractLsb __opcode 31 16)) == (0xC006#16 : (BitVec 16))) && (((Sail.BitVec.castWidth (m := 5) (Sail.BitVec.extractLsb __opcode 12 8)) == (0b00000#5 : (BitVec 5))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 2319, (do
        let size :=
          (BitVec.slice __opcode 22 2)
        let V :=
          (BitVec.slice __opcode 15 1)
        let Rs :=
          (BitVec.slice __opcode 13 2)
        let off3 :=
          (BitVec.slice __opcode 5 3)
        let Zd :=
          (BitVec.slice __opcode 1 4)
        (decode_MOVA_MZ2_ZA_B1 size V Rs
          off3 Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 16) (Sail.BitVec.extractLsb __opcode 31 16)) == (0xC046#16 : (BitVec 16))) && (((Sail.BitVec.castWidth (m := 5) (Sail.BitVec.extractLsb __opcode 12 8)) == (0b00000#5 : (BitVec 5))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 2320, (do
        let size :=
          (BitVec.slice __opcode 22 2)
        let V :=
          (BitVec.slice __opcode 15 1)
        let Rs :=
          (BitVec.slice __opcode 13 2)
        let ZAn :=
          (BitVec.slice __opcode 7 1)
        let off2 :=
          (BitVec.slice __opcode 5 2)
        let Zd :=
          (BitVec.slice __opcode 1 4)
        (decode_MOVA_MZ2_ZA_H1 size V
          Rs ZAn off2 Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 16) (Sail.BitVec.extractLsb __opcode 31 16)) == (0xC086#16 : (BitVec 16))) && (((Sail.BitVec.castWidth (m := 5) (Sail.BitVec.extractLsb __opcode 12 8)) == (0b00000#5 : (BitVec 5))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 2321, (do
        let size :=
          (BitVec.slice __opcode
            22 2)
        let V :=
          (BitVec.slice __opcode
            15 1)
        let Rs :=
          (BitVec.slice __opcode
            13 2)
        let ZAn :=
          (BitVec.slice __opcode 6
            2)
        let o1 :=
          (BitVec.slice __opcode 5
            1)
        let Zd :=
          (BitVec.slice __opcode 1
            4)
        (decode_MOVA_MZ2_ZA_W1
          size V Rs ZAn o1 Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 16) (Sail.BitVec.extractLsb __opcode 31 16)) == (0xC0C6#16 : (BitVec 16))) && (((Sail.BitVec.castWidth (m := 5) (Sail.BitVec.extractLsb __opcode 12 8)) == (0b00000#5 : (BitVec 5))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 2322, (do
        let size :=
          (BitVec.slice
            __opcode 22 2)
        let V :=
          (BitVec.slice
            __opcode 15 1)
        let Rs :=
          (BitVec.slice
            __opcode 13 2)
        let ZAn :=
          (BitVec.slice
            __opcode 5 3)
        let Zd :=
          (BitVec.slice
            __opcode 1 4)
        (decode_MOVA_MZ2_ZA_D1
          size V Rs ZAn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 16) (Sail.BitVec.extractLsb __opcode 31 16)) == (0xC006#16 : (BitVec 16))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 12 7)) == (0b001000#6 : (BitVec 6))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b00#2 : (BitVec 2))))) : Bool) : Bool), 2323, (do
        let size :=
          (BitVec.slice
            __opcode 22 2)
        let V :=
          (BitVec.slice
            __opcode 15 1)
        let Rs :=
          (BitVec.slice
            __opcode 13 2)
        let off2 :=
          (BitVec.slice
            __opcode 5 2)
        let Zd :=
          (BitVec.slice
            __opcode 2 3)
        (decode_MOVA_MZ4_ZA_B1
          size V Rs off2
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 16) (Sail.BitVec.extractLsb __opcode 31 16)) == (0xC046#16 : (BitVec 16))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 12 7)) == (0b001000#6 : (BitVec 6))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b00#2 : (BitVec 2))))) : Bool) : Bool), 2324, (do
        let size :=
          (BitVec.slice
            __opcode
            22 2)
        let V :=
          (BitVec.slice
            __opcode
            15 1)
        let Rs :=
          (BitVec.slice
            __opcode
            13 2)
        let ZAn :=
          (BitVec.slice
            __opcode 6
            1)
        let o1 :=
          (BitVec.slice
            __opcode 5
            1)
        let Zd :=
          (BitVec.slice
            __opcode 2
            3)
        (decode_MOVA_MZ4_ZA_H1
          size V Rs
          ZAn o1 Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 16) (Sail.BitVec.extractLsb __opcode 31 16)) == (0xC086#16 : (BitVec 16))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 12 7)) == (0b001000#6 : (BitVec 6))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b00#2 : (BitVec 2))))) : Bool) : Bool), 2325, (do
        let size :=
          (BitVec.slice
            __opcode
            22 2)
        let V :=
          (BitVec.slice
            __opcode
            15 1)
        let Rs :=
          (BitVec.slice
            __opcode
            13 2)
        let ZAn :=
          (BitVec.slice
            __opcode
            5 2)
        let Zd :=
          (BitVec.slice
            __opcode
            2 3)
        (decode_MOVA_MZ4_ZA_W1
          size V
          Rs ZAn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 16) (Sail.BitVec.extractLsb __opcode 31 16)) == (0xC0C6#16 : (BitVec 16))) && (((Sail.BitVec.castWidth (m := 5) (Sail.BitVec.extractLsb __opcode 12 8)) == (0b00100#5 : (BitVec 5))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b00#2 : (BitVec 2))))) : Bool) : Bool), 2326, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let V :=
          (BitVec.slice
            __opcode
            15
            1)
        let Rs :=
          (BitVec.slice
            __opcode
            13
            2)
        let ZAn :=
          (BitVec.slice
            __opcode
            5
            3)
        let Zd :=
          (BitVec.slice
            __opcode
            2
            3)
        (decode_MOVA_MZ4_ZA_D1
          size
          V Rs
          ZAn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 17) (Sail.BitVec.extractLsb __opcode 31 15)) == (0b11000000000001100#17 : (BitVec 17))) && (((Sail.BitVec.castWidth (m := 5) (Sail.BitVec.extractLsb __opcode 12 8)) == (0b01000#5 : (BitVec 5))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 2327, (do
        let Rv :=
          (BitVec.slice
            __opcode
            13
            2)
        let off3 :=
          (BitVec.slice
            __opcode
            5
            3)
        let Zd :=
          (BitVec.slice
            __opcode
            1
            4)
        (decode_MOVA_MZ_ZA2_1
          Rv
          off3
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 17) (Sail.BitVec.extractLsb __opcode 31 15)) == (0b11000000000001100#17 : (BitVec 17))) && (((Sail.BitVec.castWidth (m := 5) (Sail.BitVec.extractLsb __opcode 12 8)) == (0b01100#5 : (BitVec 5))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b00#2 : (BitVec 2))))) : Bool) : Bool), 2328, (do
        let Rv :=
          (BitVec.slice
            __opcode
            13
            2)
        let off3 :=
          (BitVec.slice
            __opcode
            5
            3)
        let Zd :=
          (BitVec.slice
            __opcode
            2
            3)
        (decode_MOVA_MZ_ZA4_1
          Rv
          off3
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100001000#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b000#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 3 3)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 2329, (do
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
        let msz :=
          (BitVec.slice
            __opcode
            13
            2)
        let PNg :=
          (BitVec.slice
            __opcode
            10
            3)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let T :=
          (BitVec.slice
            __opcode
            4
            1)
        let N :=
          (BitVec.slice
            __opcode
            3
            1)
        let Zt :=
          (BitVec.slice
            __opcode
            0
            3)
        (decode_LD1B_MZx_P_BR_2x8
          Rm
          msz
          PNg
          Rn
          T
          N
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100001000#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b001#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 3 3)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 2330, (do
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
        let msz :=
          (BitVec.slice
            __opcode
            13
            2)
        let PNg :=
          (BitVec.slice
            __opcode
            10
            3)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let T :=
          (BitVec.slice
            __opcode
            4
            1)
        let N :=
          (BitVec.slice
            __opcode
            3
            1)
        let Zt :=
          (BitVec.slice
            __opcode
            0
            3)
        (decode_LD1H_MZx_P_BR_2x8
          Rm
          msz
          PNg
          Rn
          T
          N
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100001000#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b010#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 3 3)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 2331, (do
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
        let msz :=
          (BitVec.slice
            __opcode
            13
            2)
        let PNg :=
          (BitVec.slice
            __opcode
            10
            3)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let T :=
          (BitVec.slice
            __opcode
            4
            1)
        let N :=
          (BitVec.slice
            __opcode
            3
            1)
        let Zt :=
          (BitVec.slice
            __opcode
            0
            3)
        (decode_LD1W_MZx_P_BR_2x8
          Rm
          msz
          PNg
          Rn
          T
          N
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100001000#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b011#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 3 3)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 2332, (do
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
        let msz :=
          (BitVec.slice
            __opcode
            13
            2)
        let PNg :=
          (BitVec.slice
            __opcode
            10
            3)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let T :=
          (BitVec.slice
            __opcode
            4
            1)
        let N :=
          (BitVec.slice
            __opcode
            3
            1)
        let Zt :=
          (BitVec.slice
            __opcode
            0
            3)
        (decode_LD1D_MZx_P_BR_2x8
          Rm
          msz
          PNg
          Rn
          T
          N
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100001000#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b100#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 3 2)) == (0b00#2 : (BitVec 2))))) : Bool) : Bool), 2333, (do
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
        let msz :=
          (BitVec.slice
            __opcode
            13
            2)
        let PNg :=
          (BitVec.slice
            __opcode
            10
            3)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let T :=
          (BitVec.slice
            __opcode
            4
            1)
        let N :=
          (BitVec.slice
            __opcode
            3
            1)
        let Zt :=
          (BitVec.slice
            __opcode
            0
            2)
        (decode_LD1B_MZx_P_BR_4x4
          Rm
          msz
          PNg
          Rn
          T
          N
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100001000#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b101#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 3 2)) == (0b00#2 : (BitVec 2))))) : Bool) : Bool), 2334, (do
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
        let msz :=
          (BitVec.slice
            __opcode
            13
            2)
        let PNg :=
          (BitVec.slice
            __opcode
            10
            3)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let T :=
          (BitVec.slice
            __opcode
            4
            1)
        let N :=
          (BitVec.slice
            __opcode
            3
            1)
        let Zt :=
          (BitVec.slice
            __opcode
            0
            2)
        (decode_LD1H_MZx_P_BR_4x4
          Rm
          msz
          PNg
          Rn
          T
          N
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100001000#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b110#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 3 2)) == (0b00#2 : (BitVec 2))))) : Bool) : Bool), 2335, (do
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
        let msz :=
          (BitVec.slice
            __opcode
            13
            2)
        let PNg :=
          (BitVec.slice
            __opcode
            10
            3)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let T :=
          (BitVec.slice
            __opcode
            4
            1)
        let N :=
          (BitVec.slice
            __opcode
            3
            1)
        let Zt :=
          (BitVec.slice
            __opcode
            0
            2)
        (decode_LD1W_MZx_P_BR_4x4
          Rm
          msz
          PNg
          Rn
          T
          N
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100001000#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b111#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 3 2)) == (0b00#2 : (BitVec 2))))) : Bool) : Bool), 2336, (do
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
        let msz :=
          (BitVec.slice
            __opcode
            13
            2)
        let PNg :=
          (BitVec.slice
            __opcode
            10
            3)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let T :=
          (BitVec.slice
            __opcode
            4
            1)
        let N :=
          (BitVec.slice
            __opcode
            3
            1)
        let Zt :=
          (BitVec.slice
            __opcode
            0
            2)
        (decode_LD1D_MZx_P_BR_4x4
          Rm
          msz
          PNg
          Rn
          T
          N
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100001000#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b000#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 3 3)) == (1#1 : (BitVec 1))))) : Bool) : Bool), 2337, (do
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
        let msz :=
          (BitVec.slice
            __opcode
            13
            2)
        let PNg :=
          (BitVec.slice
            __opcode
            10
            3)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let T :=
          (BitVec.slice
            __opcode
            4
            1)
        let N :=
          (BitVec.slice
            __opcode
            3
            1)
        let Zt :=
          (BitVec.slice
            __opcode
            0
            3)
        (decode_LDNT1B_MZx_P_BR_2x8
          Rm
          msz
          PNg
          Rn
          T
          N
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100001000#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b001#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 3 3)) == (1#1 : (BitVec 1))))) : Bool) : Bool), 2338, (do
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
        let msz :=
          (BitVec.slice
            __opcode
            13
            2)
        let PNg :=
          (BitVec.slice
            __opcode
            10
            3)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let T :=
          (BitVec.slice
            __opcode
            4
            1)
        let N :=
          (BitVec.slice
            __opcode
            3
            1)
        let Zt :=
          (BitVec.slice
            __opcode
            0
            3)
        (decode_LDNT1H_MZx_P_BR_2x8
          Rm
          msz
          PNg
          Rn
          T
          N
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100001000#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b010#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 3 3)) == (1#1 : (BitVec 1))))) : Bool) : Bool), 2339, (do
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
        let msz :=
          (BitVec.slice
            __opcode
            13
            2)
        let PNg :=
          (BitVec.slice
            __opcode
            10
            3)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let T :=
          (BitVec.slice
            __opcode
            4
            1)
        let N :=
          (BitVec.slice
            __opcode
            3
            1)
        let Zt :=
          (BitVec.slice
            __opcode
            0
            3)
        (decode_LDNT1W_MZx_P_BR_2x8
          Rm
          msz
          PNg
          Rn
          T
          N
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100001000#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b011#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 3 3)) == (1#1 : (BitVec 1))))) : Bool) : Bool), 2340, (do
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
        let msz :=
          (BitVec.slice
            __opcode
            13
            2)
        let PNg :=
          (BitVec.slice
            __opcode
            10
            3)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let T :=
          (BitVec.slice
            __opcode
            4
            1)
        let N :=
          (BitVec.slice
            __opcode
            3
            1)
        let Zt :=
          (BitVec.slice
            __opcode
            0
            3)
        (decode_LDNT1D_MZx_P_BR_2x8
          Rm
          msz
          PNg
          Rn
          T
          N
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100001000#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b100#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 3 2)) == (0b10#2 : (BitVec 2))))) : Bool) : Bool), 2341, (do
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
        let msz :=
          (BitVec.slice
            __opcode
            13
            2)
        let PNg :=
          (BitVec.slice
            __opcode
            10
            3)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let T :=
          (BitVec.slice
            __opcode
            4
            1)
        let N :=
          (BitVec.slice
            __opcode
            3
            1)
        let Zt :=
          (BitVec.slice
            __opcode
            0
            2)
        (decode_LDNT1B_MZx_P_BR_4x4
          Rm
          msz
          PNg
          Rn
          T
          N
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100001000#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b101#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 3 2)) == (0b10#2 : (BitVec 2))))) : Bool) : Bool), 2342, (do
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
        let msz :=
          (BitVec.slice
            __opcode
            13
            2)
        let PNg :=
          (BitVec.slice
            __opcode
            10
            3)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let T :=
          (BitVec.slice
            __opcode
            4
            1)
        let N :=
          (BitVec.slice
            __opcode
            3
            1)
        let Zt :=
          (BitVec.slice
            __opcode
            0
            2)
        (decode_LDNT1H_MZx_P_BR_4x4
          Rm
          msz
          PNg
          Rn
          T
          N
          Zt)
        (pure false))⟩ ]

end
end IsaWitness.Std.Cycle.RegistryV2.Model
