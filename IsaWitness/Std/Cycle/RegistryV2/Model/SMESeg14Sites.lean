/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Site
public import ArmFull.Fn.M1324

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.exception

def sMESeg14Sites (__opcode : BitVec 32) : List (Site Bool) := [
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0xC1#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b110110#6 : (BitVec 6))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 6 5)) == (0b10#2 : (BitVec 2)))))) : Bool) : Bool), 2690, (do
        let tsize := (BitVec.slice __opcode 22 2)
        let imm5 := (BitVec.slice __opcode 16 5)
        let N := (BitVec.slice __opcode 10 1)
        let Zn := (BitVec.slice __opcode 7 3)
        let U := (BitVec.slice __opcode 5 1)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_SQRSHRU_Z_MZ4__ tsize imm5 N Zn U Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b1100000100100011111000#22 : (BitVec 22))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 5 5)) == (0#1 : (BitVec 1)))) : Bool) : Bool), 2691, (do
        let Zn := (BitVec.slice __opcode 6 4)
        let U := (BitVec.slice __opcode 5 1)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_SQCVT_Z_MZ2__ Zn U Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b1100000100100011111000#22 : (BitVec 22))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 5 5)) == (1#1 : (BitVec 1)))) : Bool) : Bool), 2692, (do
        let Zn := (BitVec.slice __opcode 6 4)
        let U := (BitVec.slice __opcode 5 1)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_UQCVT_Z_MZ2__ Zn U Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b1100000101100011111000#22 : (BitVec 22))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 5 5)) == (0#1 : (BitVec 1)))) : Bool) : Bool), 2693, (do
        let Zn := (BitVec.slice __opcode 6 4)
        let U := (BitVec.slice __opcode 5 1)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_SQCVTU_Z_MZ2__ Zn U Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0xC1#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 13) (Sail.BitVec.extractLsb __opcode 22 10)) == (0b0110011111000#13 : (BitVec 13))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 6 5)) == (0b10#2 : (BitVec 2))))) : Bool) : Bool), 2694, (do
        let sz := (BitVec.slice __opcode 23 1)
        let Zn := (BitVec.slice __opcode 7 3)
        let N := (BitVec.slice __opcode 6 1)
        let U := (BitVec.slice __opcode 5 1)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_SQCVTN_Z_MZ4__ sz Zn N U Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0xC1#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 13) (Sail.BitVec.extractLsb __opcode 22 10)) == (0b0110011111000#13 : (BitVec 13))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 6 5)) == (0b11#2 : (BitVec 2))))) : Bool) : Bool), 2695, (do
        let sz := (BitVec.slice __opcode 23 1)
        let Zn := (BitVec.slice __opcode 7 3)
        let N := (BitVec.slice __opcode 6 1)
        let U := (BitVec.slice __opcode 5 1)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_UQCVTN_Z_MZ4__ sz Zn N U Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0xC1#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 13) (Sail.BitVec.extractLsb __opcode 22 10)) == (0b1110011111000#13 : (BitVec 13))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 6 5)) == (0b10#2 : (BitVec 2))))) : Bool) : Bool), 2696, (do
        let sz := (BitVec.slice __opcode 23 1)
        let Zn := (BitVec.slice __opcode 7 3)
        let N := (BitVec.slice __opcode 6 1)
        let U := (BitVec.slice __opcode 5 1)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_SQCVTUN_Z_MZ4__ sz Zn N U Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0xC1#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 13) (Sail.BitVec.extractLsb __opcode 22 10)) == (0b0110011111000#13 : (BitVec 13))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 6 5)) == (0b00#2 : (BitVec 2))))) : Bool) : Bool), 2697, (do
        let sz := (BitVec.slice __opcode 23 1)
        let Zn := (BitVec.slice __opcode 7 3)
        let N := (BitVec.slice __opcode 6 1)
        let U := (BitVec.slice __opcode 5 1)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_SQCVT_Z_MZ4__ sz Zn N U Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0xC1#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 13) (Sail.BitVec.extractLsb __opcode 22 10)) == (0b0110011111000#13 : (BitVec 13))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 6 5)) == (0b01#2 : (BitVec 2))))) : Bool) : Bool), 2698, (do
        let sz := (BitVec.slice __opcode 23 1)
        let Zn := (BitVec.slice __opcode 7 3)
        let N := (BitVec.slice __opcode 6 1)
        let U := (BitVec.slice __opcode 5 1)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_UQCVT_Z_MZ4__ sz Zn N U Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0xC1#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 13) (Sail.BitVec.extractLsb __opcode 22 10)) == (0b1110011111000#13 : (BitVec 13))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 6 5)) == (0b00#2 : (BitVec 2))))) : Bool) : Bool), 2699, (do
        let sz := (BitVec.slice __opcode 23 1)
        let Zn := (BitVec.slice __opcode 7 3)
        let N := (BitVec.slice __opcode 6 1)
        let U := (BitVec.slice __opcode 5 1)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_SQCVTU_Z_MZ4__ sz Zn N U Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0xC1#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b110100#6 : (BitVec 6))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (0#1 : (BitVec 1)))))) : Bool) : Bool), 2700, (do
        let size := (BitVec.slice __opcode 22 2)
        let Zm := (BitVec.slice __opcode 16 5)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zd := (BitVec.slice __opcode 1 4)
        (decode_ZIP_MZ_ZZ_2 size Zm Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0xC1#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b110100#6 : (BitVec 6))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (1#1 : (BitVec 1)))))) : Bool) : Bool), 2701, (do
        let size := (BitVec.slice __opcode 22 2)
        let Zm := (BitVec.slice __opcode 16 5)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zd := (BitVec.slice __opcode 1 4)
        (decode_UZP_MZ_ZZ_2 size Zm Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11000001001#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b110101#6 : (BitVec 6))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 2702, (do
        let Zm := (BitVec.slice __opcode 16 5)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zd := (BitVec.slice __opcode 1 4)
        (decode_ZIP_MZ_ZZ_2Q Zm Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11000001001#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b110101#6 : (BitVec 6))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (1#1 : (BitVec 1))))) : Bool) : Bool), 2703, (do
        let Zm := (BitVec.slice __opcode 16 5)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zd := (BitVec.slice __opcode 1 4)
        (decode_UZP_MZ_ZZ_2Q Zm Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0xC1#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0xDB8#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 6 5)) == (0b00#2 : (BitVec 2))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b00#2 : (BitVec 2)))))) : Bool) : Bool), 2704, (do
        let size :=
          (BitVec.slice __opcode 22 2)
        let Zn := (BitVec.slice __opcode 7 3)
        let Zd := (BitVec.slice __opcode 2 3)
        (decode_ZIP_MZ_Z_4 size Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0xC1#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0xDB8#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 6 5)) == (0b00#2 : (BitVec 2))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b10#2 : (BitVec 2)))))) : Bool) : Bool), 2705, (do
        let size :=
          (BitVec.slice __opcode 22 2)
        let Zn :=
          (BitVec.slice __opcode 7 3)
        let Zd :=
          (BitVec.slice __opcode 2 3)
        (decode_UZP_MZ_Z_4 size Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b1100000100110111111000#22 : (BitVec 22))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 6 5)) == (0b00#2 : (BitVec 2))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b00#2 : (BitVec 2))))) : Bool) : Bool), 2706, (do
        let Zn :=
          (BitVec.slice __opcode 7 3)
        let Zd :=
          (BitVec.slice __opcode 2 3)
        (decode_ZIP_MZ_Z_4Q Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b1100000100110111111000#22 : (BitVec 22))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 6 5)) == (0b00#2 : (BitVec 2))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b10#2 : (BitVec 2))))) : Bool) : Bool), 2707, (do
        let Zn :=
          (BitVec.slice __opcode 7
            3)
        let Zd :=
          (BitVec.slice __opcode 2
            3)
        (decode_UZP_MZ_Z_4Q Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0xC1#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 16 13)) == (0x4#4 : (BitVec 4))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 5 5)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (0#1 : (BitVec 1))))))) : Bool) : Bool), 2708, (do
        let size :=
          (BitVec.slice
            __opcode 22 2)
        let Zm :=
          (BitVec.slice
            __opcode 17 4)
        let PNg :=
          (BitVec.slice
            __opcode 10 3)
        let Zn :=
          (BitVec.slice
            __opcode 6 4)
        let Zd :=
          (BitVec.slice
            __opcode 1 4)
        (decode_SEL_MZ_P_ZZ_2
          size Zm PNg Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0xC1#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 5) (Sail.BitVec.extractLsb __opcode 17 13)) == (0b01100#5 : (BitVec 5))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 6 5)) == (0b00#2 : (BitVec 2))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b00#2 : (BitVec 2))))))) : Bool) : Bool), 2709, (do
        let size :=
          (BitVec.slice
            __opcode 22 2)
        let Zm :=
          (BitVec.slice
            __opcode 18 3)
        let PNg :=
          (BitVec.slice
            __opcode 10 3)
        let Zn :=
          (BitVec.slice
            __opcode 7 3)
        let Zd :=
          (BitVec.slice
            __opcode 2 3)
        (decode_SEL_MZ_P_ZZ_4
          size Zm PNg Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10000000100#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 4 2)) == (0b010#3 : (BitVec 3)))) : Bool) : Bool), 2710, (do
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
            2)
        (decode_BMOPA_ZA_PP_ZZ_32
          Zm Pm Pn Zn
          S ZAda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10000000100#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 4 2)) == (0b110#3 : (BitVec 3)))) : Bool) : Bool), 2711, (do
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
            __opcode
            5 5)
        let S :=
          (BitVec.slice
            __opcode
            4 1)
        let ZAda :=
          (BitVec.slice
            __opcode
            0 2)
        (decode_BMOPS_ZA_PP_ZZ_32
          Zm Pm Pn
          Zn S
          ZAda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100000100#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 4 2)) == (0b010#3 : (BitVec 3)))) : Bool) : Bool), 2712, (do
        let u0 :=
          (BitVec.slice
            __opcode
            24
            1)
        let Zm :=
          (BitVec.slice
            __opcode
            16
            5)
        let Pm :=
          (BitVec.slice
            __opcode
            13
            3)
        let Pn :=
          (BitVec.slice
            __opcode
            10
            3)
        let Zn :=
          (BitVec.slice
            __opcode
            5
            5)
        let S :=
          (BitVec.slice
            __opcode
            4
            1)
        let ZAda :=
          (BitVec.slice
            __opcode
            0
            2)
        (decode_SMOPA_ZA32_PP_ZZ_16
          u0
          Zm
          Pm
          Pn
          Zn S
          ZAda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100001100#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 4 2)) == (0b010#3 : (BitVec 3)))) : Bool) : Bool), 2713, (do
        let u0 :=
          (BitVec.slice
            __opcode
            24
            1)
        let Zm :=
          (BitVec.slice
            __opcode
            16
            5)
        let Pm :=
          (BitVec.slice
            __opcode
            13
            3)
        let Pn :=
          (BitVec.slice
            __opcode
            10
            3)
        let Zn :=
          (BitVec.slice
            __opcode
            5
            5)
        let S :=
          (BitVec.slice
            __opcode
            4
            1)
        let ZAda :=
          (BitVec.slice
            __opcode
            0
            2)
        (decode_UMOPA_ZA32_PP_ZZ_16
          u0
          Zm
          Pm
          Pn
          Zn
          S
          ZAda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100000100#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 4 2)) == (0b110#3 : (BitVec 3)))) : Bool) : Bool), 2714, (do
        let u0 :=
          (BitVec.slice
            __opcode
            24
            1)
        let Zm :=
          (BitVec.slice
            __opcode
            16
            5)
        let Pm :=
          (BitVec.slice
            __opcode
            13
            3)
        let Pn :=
          (BitVec.slice
            __opcode
            10
            3)
        let Zn :=
          (BitVec.slice
            __opcode
            5
            5)
        let S :=
          (BitVec.slice
            __opcode
            4
            1)
        let ZAda :=
          (BitVec.slice
            __opcode
            0
            2)
        (decode_SMOPS_ZA32_PP_ZZ_16
          u0
          Zm
          Pm
          Pn
          Zn
          S
          ZAda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100001100#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 4 2)) == (0b110#3 : (BitVec 3)))) : Bool) : Bool), 2715, (do
        let u0 :=
          (BitVec.slice
            __opcode
            24
            1)
        let Zm :=
          (BitVec.slice
            __opcode
            16
            5)
        let Pm :=
          (BitVec.slice
            __opcode
            13
            3)
        let Pn :=
          (BitVec.slice
            __opcode
            10
            3)
        let Zn :=
          (BitVec.slice
            __opcode
            5
            5)
        let S :=
          (BitVec.slice
            __opcode
            4
            1)
        let ZAda :=
          (BitVec.slice
            __opcode
            0
            2)
        (decode_UMOPS_ZA32_PP_ZZ_16
          u0
          Zm
          Pm
          Pn
          Zn
          S
          ZAda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 14) (Sail.BitVec.extractLsb __opcode 31 18)) == (0b11000000110011#14 : (BitVec 14))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b00#2 : (BitVec 2)))) : Bool) : Bool), 2716, (do
        let i4 :=
          (BitVec.slice
            __opcode
            14
            4)
        let size :=
          (BitVec.slice
            __opcode
            12
            2)
        let Zn :=
          (BitVec.slice
            __opcode
            5
            5)
        let Zd :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_LUTI2_Z_ZTZ__
          i4
          size
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 15) (Sail.BitVec.extractLsb __opcode 31 17)) == (0b110000001100101#15 : (BitVec 15))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b00#2 : (BitVec 2)))) : Bool) : Bool), 2717, (do
        let i3 :=
          (BitVec.slice
            __opcode
            14
            3)
        let size :=
          (BitVec.slice
            __opcode
            12
            2)
        let Zn :=
          (BitVec.slice
            __opcode
            5
            5)
        let Zd :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_LUTI4_Z_ZTZ__
          i3
          size
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 14) (Sail.BitVec.extractLsb __opcode 31 18)) == (0b11000000100011#14 : (BitVec 14))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 14 14)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b00#2 : (BitVec 2))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (0#1 : (BitVec 1)))))) : Bool) : Bool), 2718, (do
        let i3 :=
          (BitVec.slice
            __opcode
            15
            3)
        let size :=
          (BitVec.slice
            __opcode
            12
            2)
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
        (decode_LUTI2_MZ2_ZTZ_1
          i3
          size
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 15) (Sail.BitVec.extractLsb __opcode 31 17)) == (0b110000001000101#15 : (BitVec 15))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 14 14)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b00#2 : (BitVec 2))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (0#1 : (BitVec 1)))))) : Bool) : Bool), 2719, (do
        let i2 :=
          (BitVec.slice
            __opcode
            15
            2)
        let size :=
          (BitVec.slice
            __opcode
            12
            2)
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
        (decode_LUTI4_MZ2_ZTZ_1
          i2
          size
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 14) (Sail.BitVec.extractLsb __opcode 31 18)) == (0b11000000100011#14 : (BitVec 14))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 15 14)) == (0b10#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b00#2 : (BitVec 2))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b00#2 : (BitVec 2)))))) : Bool) : Bool), 2720, (do
        let i2 :=
          (BitVec.slice
            __opcode
            16
            2)
        let size :=
          (BitVec.slice
            __opcode
            12
            2)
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
        (decode_LUTI2_MZ4_ZTZ_1
          i2
          size
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 15) (Sail.BitVec.extractLsb __opcode 31 17)) == (0b110000001000101#15 : (BitVec 15))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 15 14)) == (0b10#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b00#2 : (BitVec 2))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b00#2 : (BitVec 2)))))) : Bool) : Bool), 2721, (do
        let i1 :=
          (BitVec.slice
            __opcode
            16
            1)
        let size :=
          (BitVec.slice
            __opcode
            12
            2)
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
        (decode_LUTI4_MZ4_ZTZ_1
          i1
          size
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b1110000100011111100000#22 : (BitVec 22))) && ((Sail.BitVec.castWidth (m := 5) (Sail.BitVec.extractLsb __opcode 4 0)) == (0b00000#5 : (BitVec 5)))) : Bool) : Bool), 2722, (do
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        (decode_LDR_ZT_BR__
          Rn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b1110000100111111100000#22 : (BitVec 22))) && ((Sail.BitVec.castWidth (m := 5) (Sail.BitVec.extractLsb __opcode 4 0)) == (0b00000#5 : (BitVec 5)))) : Bool) : Bool), 2723, (do
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        (decode_STR_ZT_BR__
          Rn)
        (pure false))⟩,
    ⟨(((__opcode == 0b11000000010010000000000000000001#32) : Bool) : Bool), 2724, (do
        (decode_ZERO_ZT_I__
          ())
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 17) (Sail.BitVec.extractLsb __opcode 31 15)) == (0b11000000010011000#17 : (BitVec 17))) && ((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 11 5)) == (0b0011111#7 : (BitVec 7)))) : Bool) : Bool), 2725, (do
        let off3 :=
          (BitVec.slice
            __opcode
            12
            3)
        let Rt :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_MOVT_R_ZT__
          off3
          Rt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 17) (Sail.BitVec.extractLsb __opcode 31 15)) == (0b11000000010011100#17 : (BitVec 17))) && ((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 11 5)) == (0b0011111#7 : (BitVec 7)))) : Bool) : Bool), 2726, (do
        let off3 :=
          (BitVec.slice
            __opcode
            12
            3)
        let Rt :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_MOVT_ZT_R__
          off3
          Rt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 17) (Sail.BitVec.extractLsb __opcode 31 15)) == (0b11000000000011000#17 : (BitVec 17))) && ((Sail.BitVec.castWidth (m := 10) (Sail.BitVec.extractLsb __opcode 12 3)) == (0b0000000000#10 : (BitVec 10)))) : Bool) : Bool), 2730, (do
        let Rv :=
          (BitVec.slice
            __opcode
            13
            2)
        let off3 :=
          (BitVec.slice
            __opcode
            0
            3)
        (decode_ZERO_ZA1_RI_2
          Rv
          off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 17) (Sail.BitVec.extractLsb __opcode 31 15)) == (0b11000000000011100#17 : (BitVec 17))) && ((Sail.BitVec.castWidth (m := 10) (Sail.BitVec.extractLsb __opcode 12 3)) == (0b0000000000#10 : (BitVec 10)))) : Bool) : Bool), 2731, (do
        let Rv :=
          (BitVec.slice
            __opcode
            13
            2)
        let off3 :=
          (BitVec.slice
            __opcode
            0
            3)
        (decode_ZERO_ZA1_RI_4
          Rv
          off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 17) (Sail.BitVec.extractLsb __opcode 31 15)) == (0b11000000000011001#17 : (BitVec 17))) && ((Sail.BitVec.castWidth (m := 10) (Sail.BitVec.extractLsb __opcode 12 3)) == (0b0000000000#10 : (BitVec 10)))) : Bool) : Bool), 2732, (do
        let Rv :=
          (BitVec.slice
            __opcode
            13
            2)
        let off3 :=
          (BitVec.slice
            __opcode
            0
            3)
        (decode_ZERO_ZA2_RI_1
          Rv
          off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 17) (Sail.BitVec.extractLsb __opcode 31 15)) == (0b11000000000011010#17 : (BitVec 17))) && ((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 12 2)) == (0b00000000000#11 : (BitVec 11)))) : Bool) : Bool), 2733, (do
        let Rv :=
          (BitVec.slice
            __opcode
            13
            2)
        let off2 :=
          (BitVec.slice
            __opcode
            0
            2)
        (decode_ZERO_ZA2_RI_2
          Rv
          off2)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 17) (Sail.BitVec.extractLsb __opcode 31 15)) == (0b11000000000011011#17 : (BitVec 17))) && ((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 12 2)) == (0b00000000000#11 : (BitVec 11)))) : Bool) : Bool), 2734, (do
        let Rv :=
          (BitVec.slice
            __opcode
            13
            2)
        let off2 :=
          (BitVec.slice
            __opcode
            0
            2)
        (decode_ZERO_ZA2_RI_4
          Rv
          off2)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 17) (Sail.BitVec.extractLsb __opcode 31 15)) == (0b11000000000011101#17 : (BitVec 17))) && ((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 12 2)) == (0b00000000000#11 : (BitVec 11)))) : Bool) : Bool), 2735, (do
        let Rv :=
          (BitVec.slice
            __opcode
            13
            2)
        let off2 :=
          (BitVec.slice
            __opcode
            0
            2)
        (decode_ZERO_ZA4_RI_1
          Rv
          off2)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 17) (Sail.BitVec.extractLsb __opcode 31 15)) == (0b11000000000011110#17 : (BitVec 17))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 12 1)) == (0x000#12 : (BitVec 12)))) : Bool) : Bool), 2736, (do
        let Rv :=
          (BitVec.slice
            __opcode
            13
            2)
        let o1 :=
          (BitVec.slice
            __opcode
            0
            1)
        (decode_ZERO_ZA4_RI_2
          Rv
          o1)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 17) (Sail.BitVec.extractLsb __opcode 31 15)) == (0b11000000000011111#17 : (BitVec 17))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 12 1)) == (0x000#12 : (BitVec 12)))) : Bool) : Bool), 2737, (do
        let Rv :=
          (BitVec.slice
            __opcode
            13
            2)
        let o1 :=
          (BitVec.slice
            __opcode
            0
            1)
        (decode_ZERO_ZA4_RI_4
          Rv
          o1)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 14) (Sail.BitVec.extractLsb __opcode 31 18)) == (0b11000000100111#14 : (BitVec 14))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 14 14)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b00#2 : (BitVec 2))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 3 3)) == (0#1 : (BitVec 1)))))) : Bool) : Bool), 2738, (do
        let i3 :=
          (BitVec.slice
            __opcode
            15
            3)
        let size :=
          (BitVec.slice
            __opcode
            12
            2)
        let Zn :=
          (BitVec.slice
            __opcode
            5
            5)
        let D :=
          (BitVec.slice
            __opcode
            4
            1)
        let Zd :=
          (BitVec.slice
            __opcode
            0
            3)
        (decode_LUTI2_MZ2_ZTZ_8
          i3
          size
          Zn
          D
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 15) (Sail.BitVec.extractLsb __opcode 31 17)) == (0b110000001001101#15 : (BitVec 15))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 14 14)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b00#2 : (BitVec 2))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 3 3)) == (0#1 : (BitVec 1)))))) : Bool) : Bool), 2739, (do
        let i2 :=
          (BitVec.slice
            __opcode
            15
            2)
        let size :=
          (BitVec.slice
            __opcode
            12
            2)
        let Zn :=
          (BitVec.slice
            __opcode
            5
            5)
        let D :=
          (BitVec.slice
            __opcode
            4
            1)
        let Zd :=
          (BitVec.slice
            __opcode
            0
            3)
        (decode_LUTI4_MZ2_ZTZ_8
          i2
          size
          Zn
          D
          Zd)
        (pure false))⟩ ]

end
end IsaWitness.Std.Cycle.RegistryV2.Model
