/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Site
public import ArmFull.Fn.M1488

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.exception

def sMESeg2Sites (__opcode : BitVec 32) : List (Site Bool) := [
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100001100#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 4 2)) == (0b000#3 : (BitVec 3)))) : Bool) : Bool), 2268, (do
        let u0 := (BitVec.slice __opcode 24 1)
        let u1 := (BitVec.slice __opcode 21 1)
        let Zm := (BitVec.slice __opcode 16 5)
        let Pm := (BitVec.slice __opcode 13 3)
        let Pn := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let S := (BitVec.slice __opcode 4 1)
        let ZAda := (BitVec.slice __opcode 0 2)
        (decode_USMOPA_ZA_PP_ZZ_32 u0 u1 Zm Pm Pn Zn S ZAda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100001101#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 4 2)) == (0b000#3 : (BitVec 3)))) : Bool) : Bool), 2269, (do
        let u0 := (BitVec.slice __opcode 24 1)
        let u1 := (BitVec.slice __opcode 21 1)
        let Zm := (BitVec.slice __opcode 16 5)
        let Pm := (BitVec.slice __opcode 13 3)
        let Pn := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let S := (BitVec.slice __opcode 4 1)
        let ZAda := (BitVec.slice __opcode 0 2)
        (decode_UMOPA_ZA_PP_ZZ_32 u0 u1 Zm Pm Pn Zn S ZAda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100000100#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 4 2)) == (0b100#3 : (BitVec 3)))) : Bool) : Bool), 2270, (do
        let u0 := (BitVec.slice __opcode 24 1)
        let u1 := (BitVec.slice __opcode 21 1)
        let Zm := (BitVec.slice __opcode 16 5)
        let Pm := (BitVec.slice __opcode 13 3)
        let Pn := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let S := (BitVec.slice __opcode 4 1)
        let ZAda := (BitVec.slice __opcode 0 2)
        (decode_SMOPS_ZA_PP_ZZ_32 u0 u1 Zm Pm Pn Zn S ZAda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100000101#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 4 2)) == (0b100#3 : (BitVec 3)))) : Bool) : Bool), 2271, (do
        let u0 := (BitVec.slice __opcode 24 1)
        let u1 := (BitVec.slice __opcode 21 1)
        let Zm := (BitVec.slice __opcode 16 5)
        let Pm := (BitVec.slice __opcode 13 3)
        let Pn := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let S := (BitVec.slice __opcode 4 1)
        let ZAda := (BitVec.slice __opcode 0 2)
        (decode_SUMOPS_ZA_PP_ZZ_32 u0 u1 Zm Pm Pn Zn S ZAda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100001100#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 4 2)) == (0b100#3 : (BitVec 3)))) : Bool) : Bool), 2272, (do
        let u0 := (BitVec.slice __opcode 24 1)
        let u1 := (BitVec.slice __opcode 21 1)
        let Zm := (BitVec.slice __opcode 16 5)
        let Pm := (BitVec.slice __opcode 13 3)
        let Pn := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let S := (BitVec.slice __opcode 4 1)
        let ZAda := (BitVec.slice __opcode 0 2)
        (decode_USMOPS_ZA_PP_ZZ_32 u0 u1 Zm Pm Pn Zn S ZAda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100001101#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 4 2)) == (0b100#3 : (BitVec 3)))) : Bool) : Bool), 2273, (do
        let u0 := (BitVec.slice __opcode 24 1)
        let u1 := (BitVec.slice __opcode 21 1)
        let Zm := (BitVec.slice __opcode 16 5)
        let Pm := (BitVec.slice __opcode 13 3)
        let Pn := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let S := (BitVec.slice __opcode 4 1)
        let ZAda := (BitVec.slice __opcode 0 2)
        (decode_UMOPS_ZA_PP_ZZ_32 u0 u1 Zm Pm Pn Zn S ZAda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100000110#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 4 3)) == (0b00#2 : (BitVec 2)))) : Bool) : Bool), 2274, (do
        let u0 := (BitVec.slice __opcode 24 1)
        let u1 := (BitVec.slice __opcode 21 1)
        let Zm := (BitVec.slice __opcode 16 5)
        let Pm := (BitVec.slice __opcode 13 3)
        let Pn := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let S := (BitVec.slice __opcode 4 1)
        let ZAda := (BitVec.slice __opcode 0 3)
        (decode_SMOPA_ZA_PP_ZZ_64 u0 u1 Zm Pm Pn Zn S ZAda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100000111#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 4 3)) == (0b00#2 : (BitVec 2)))) : Bool) : Bool), 2275, (do
        let u0 := (BitVec.slice __opcode 24 1)
        let u1 := (BitVec.slice __opcode 21 1)
        let Zm := (BitVec.slice __opcode 16 5)
        let Pm := (BitVec.slice __opcode 13 3)
        let Pn := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let S := (BitVec.slice __opcode 4 1)
        let ZAda := (BitVec.slice __opcode 0 3)
        (decode_SUMOPA_ZA_PP_ZZ_64 u0 u1 Zm Pm Pn Zn S ZAda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100001110#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 4 3)) == (0b00#2 : (BitVec 2)))) : Bool) : Bool), 2276, (do
        let u0 := (BitVec.slice __opcode 24 1)
        let u1 := (BitVec.slice __opcode 21 1)
        let Zm := (BitVec.slice __opcode 16 5)
        let Pm := (BitVec.slice __opcode 13 3)
        let Pn := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let S := (BitVec.slice __opcode 4 1)
        let ZAda := (BitVec.slice __opcode 0 3)
        (decode_USMOPA_ZA_PP_ZZ_64 u0 u1 Zm Pm Pn Zn S ZAda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100001111#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 4 3)) == (0b00#2 : (BitVec 2)))) : Bool) : Bool), 2277, (do
        let u0 := (BitVec.slice __opcode 24 1)
        let u1 := (BitVec.slice __opcode 21 1)
        let Zm := (BitVec.slice __opcode 16 5)
        let Pm := (BitVec.slice __opcode 13 3)
        let Pn := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let S := (BitVec.slice __opcode 4 1)
        let ZAda := (BitVec.slice __opcode 0 3)
        (decode_UMOPA_ZA_PP_ZZ_64 u0 u1 Zm Pm Pn Zn S ZAda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100000110#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 4 3)) == (0b10#2 : (BitVec 2)))) : Bool) : Bool), 2278, (do
        let u0 := (BitVec.slice __opcode 24 1)
        let u1 := (BitVec.slice __opcode 21 1)
        let Zm := (BitVec.slice __opcode 16 5)
        let Pm := (BitVec.slice __opcode 13 3)
        let Pn := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let S := (BitVec.slice __opcode 4 1)
        let ZAda := (BitVec.slice __opcode 0 3)
        (decode_SMOPS_ZA_PP_ZZ_64 u0 u1 Zm Pm Pn Zn S ZAda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100000111#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 4 3)) == (0b10#2 : (BitVec 2)))) : Bool) : Bool), 2279, (do
        let u0 := (BitVec.slice __opcode 24 1)
        let u1 := (BitVec.slice __opcode 21 1)
        let Zm := (BitVec.slice __opcode 16 5)
        let Pm := (BitVec.slice __opcode 13 3)
        let Pn := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let S := (BitVec.slice __opcode 4 1)
        let ZAda := (BitVec.slice __opcode 0 3)
        (decode_SUMOPS_ZA_PP_ZZ_64 u0 u1 Zm Pm Pn Zn S
          ZAda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100001110#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 4 3)) == (0b10#2 : (BitVec 2)))) : Bool) : Bool), 2280, (do
        let u0 := (BitVec.slice __opcode 24 1)
        let u1 := (BitVec.slice __opcode 21 1)
        let Zm := (BitVec.slice __opcode 16 5)
        let Pm := (BitVec.slice __opcode 13 3)
        let Pn := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let S := (BitVec.slice __opcode 4 1)
        let ZAda := (BitVec.slice __opcode 0 3)
        (decode_USMOPS_ZA_PP_ZZ_64 u0 u1 Zm Pm Pn Zn S
          ZAda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100001111#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 4 3)) == (0b10#2 : (BitVec 2)))) : Bool) : Bool), 2281, (do
        let u0 := (BitVec.slice __opcode 24 1)
        let u1 := (BitVec.slice __opcode 21 1)
        let Zm := (BitVec.slice __opcode 16 5)
        let Pm := (BitVec.slice __opcode 13 3)
        let Pn := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let S := (BitVec.slice __opcode 4 1)
        let ZAda := (BitVec.slice __opcode 0 3)
        (decode_UMOPS_ZA_PP_ZZ_64 u0 u1 Zm Pm Pn
          Zn S ZAda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 16) (Sail.BitVec.extractLsb __opcode 31 16)) == (0xC000#16 : (BitVec 16))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1)))) : Bool) : Bool), 2282, (do
        let size :=
          (BitVec.slice __opcode 22 2)
        let Q := (BitVec.slice __opcode 16 1)
        let V := (BitVec.slice __opcode 15 1)
        let Rs := (BitVec.slice __opcode 13 2)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let off4 :=
          (BitVec.slice __opcode 0 4)
        (decode_MOVA_ZA_P_RZ_B size Q V Rs Pg
          Zn off4)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 16) (Sail.BitVec.extractLsb __opcode 31 16)) == (0xC040#16 : (BitVec 16))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1)))) : Bool) : Bool), 2283, (do
        let size :=
          (BitVec.slice __opcode 22 2)
        let Q :=
          (BitVec.slice __opcode 16 1)
        let V :=
          (BitVec.slice __opcode 15 1)
        let Rs :=
          (BitVec.slice __opcode 13 2)
        let Pg :=
          (BitVec.slice __opcode 10 3)
        let Zn :=
          (BitVec.slice __opcode 5 5)
        let ZAd :=
          (BitVec.slice __opcode 3 1)
        let off3 :=
          (BitVec.slice __opcode 0 3)
        (decode_MOVA_ZA_P_RZ_H size Q V Rs
          Pg Zn ZAd off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 16) (Sail.BitVec.extractLsb __opcode 31 16)) == (0xC080#16 : (BitVec 16))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1)))) : Bool) : Bool), 2284, (do
        let size :=
          (BitVec.slice __opcode 22 2)
        let Q :=
          (BitVec.slice __opcode 16 1)
        let V :=
          (BitVec.slice __opcode 15 1)
        let Rs :=
          (BitVec.slice __opcode 13 2)
        let Pg :=
          (BitVec.slice __opcode 10 3)
        let Zn :=
          (BitVec.slice __opcode 5 5)
        let ZAd :=
          (BitVec.slice __opcode 2 2)
        let off2 :=
          (BitVec.slice __opcode 0 2)
        (decode_MOVA_ZA_P_RZ_W size Q
          V Rs Pg Zn ZAd off2)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 16) (Sail.BitVec.extractLsb __opcode 31 16)) == (0xC0C0#16 : (BitVec 16))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1)))) : Bool) : Bool), 2285, (do
        let size :=
          (BitVec.slice __opcode
            22 2)
        let Q :=
          (BitVec.slice __opcode
            16 1)
        let V :=
          (BitVec.slice __opcode
            15 1)
        let Rs :=
          (BitVec.slice __opcode
            13 2)
        let Pg :=
          (BitVec.slice __opcode
            10 3)
        let Zn :=
          (BitVec.slice __opcode 5
            5)
        let ZAd :=
          (BitVec.slice __opcode 1
            3)
        let o1 :=
          (BitVec.slice __opcode 0
            1)
        (decode_MOVA_ZA_P_RZ_D
          size Q V Rs Pg Zn ZAd o1)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 16) (Sail.BitVec.extractLsb __opcode 31 16)) == (0xC0C1#16 : (BitVec 16))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1)))) : Bool) : Bool), 2286, (do
        let size :=
          (BitVec.slice
            __opcode 22 2)
        let Q :=
          (BitVec.slice
            __opcode 16 1)
        let V :=
          (BitVec.slice
            __opcode 15 1)
        let Rs :=
          (BitVec.slice
            __opcode 13 2)
        let Pg :=
          (BitVec.slice
            __opcode 10 3)
        let Zn :=
          (BitVec.slice
            __opcode 5 5)
        let ZAd :=
          (BitVec.slice
            __opcode 0 4)
        (decode_MOVA_ZA_P_RZ_Q
          size Q V Rs Pg Zn
          ZAd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 16) (Sail.BitVec.extractLsb __opcode 31 16)) == (0xC002#16 : (BitVec 16))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 9 9)) == (0#1 : (BitVec 1)))) : Bool) : Bool), 2287, (do
        let size :=
          (BitVec.slice
            __opcode 22 2)
        let Q :=
          (BitVec.slice
            __opcode 16 1)
        let V :=
          (BitVec.slice
            __opcode 15 1)
        let Rs :=
          (BitVec.slice
            __opcode 13 2)
        let Pg :=
          (BitVec.slice
            __opcode 10 3)
        let off4 :=
          (BitVec.slice
            __opcode 5 4)
        let Zd :=
          (BitVec.slice
            __opcode 0 5)
        (decode_MOVA_Z_P_RZA_B
          size Q V Rs Pg
          off4 Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 16) (Sail.BitVec.extractLsb __opcode 31 16)) == (0xC042#16 : (BitVec 16))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 9 9)) == (0#1 : (BitVec 1)))) : Bool) : Bool), 2288, (do
        let size :=
          (BitVec.slice
            __opcode
            22 2)
        let Q :=
          (BitVec.slice
            __opcode
            16 1)
        let V :=
          (BitVec.slice
            __opcode
            15 1)
        let Rs :=
          (BitVec.slice
            __opcode
            13 2)
        let Pg :=
          (BitVec.slice
            __opcode
            10 3)
        let ZAn :=
          (BitVec.slice
            __opcode 8
            1)
        let off3 :=
          (BitVec.slice
            __opcode 5
            3)
        let Zd :=
          (BitVec.slice
            __opcode 0
            5)
        (decode_MOVA_Z_P_RZA_H
          size Q V Rs
          Pg ZAn off3
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 16) (Sail.BitVec.extractLsb __opcode 31 16)) == (0xC082#16 : (BitVec 16))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 9 9)) == (0#1 : (BitVec 1)))) : Bool) : Bool), 2289, (do
        let size :=
          (BitVec.slice
            __opcode
            22 2)
        let Q :=
          (BitVec.slice
            __opcode
            16 1)
        let V :=
          (BitVec.slice
            __opcode
            15 1)
        let Rs :=
          (BitVec.slice
            __opcode
            13 2)
        let Pg :=
          (BitVec.slice
            __opcode
            10 3)
        let ZAn :=
          (BitVec.slice
            __opcode
            7 2)
        let off2 :=
          (BitVec.slice
            __opcode
            5 2)
        let Zd :=
          (BitVec.slice
            __opcode
            0 5)
        (decode_MOVA_Z_P_RZA_W
          size Q V
          Rs Pg
          ZAn off2
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 16) (Sail.BitVec.extractLsb __opcode 31 16)) == (0xC0C2#16 : (BitVec 16))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 9 9)) == (0#1 : (BitVec 1)))) : Bool) : Bool), 2290, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let Q :=
          (BitVec.slice
            __opcode
            16
            1)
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
        let Pg :=
          (BitVec.slice
            __opcode
            10
            3)
        let ZAn :=
          (BitVec.slice
            __opcode
            6
            3)
        let o1 :=
          (BitVec.slice
            __opcode
            5
            1)
        let Zd :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_MOVA_Z_P_RZA_D
          size
          Q V
          Rs
          Pg
          ZAn
          o1
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 16) (Sail.BitVec.extractLsb __opcode 31 16)) == (0xC0C3#16 : (BitVec 16))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 9 9)) == (0#1 : (BitVec 1)))) : Bool) : Bool), 2291, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let Q :=
          (BitVec.slice
            __opcode
            16
            1)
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
        let Pg :=
          (BitVec.slice
            __opcode
            10
            3)
        let ZAn :=
          (BitVec.slice
            __opcode
            5
            4)
        let Zd :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_MOVA_Z_P_RZA_Q
          size
          Q
          V
          Rs
          Pg
          ZAn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 17) (Sail.BitVec.extractLsb __opcode 31 15)) == (0b11100001000000000#17 : (BitVec 17))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b000#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 2292, (do
        let Rv :=
          (BitVec.slice
            __opcode
            13
            2)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let off4 :=
          (BitVec.slice
            __opcode
            0
            4)
        (decode_LDR_ZA_RI__
          Rv
          Rn
          off4)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 17) (Sail.BitVec.extractLsb __opcode 31 15)) == (0b11100001001000000#17 : (BitVec 17))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b000#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 2293, (do
        let Rv :=
          (BitVec.slice
            __opcode
            13
            2)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let off4 :=
          (BitVec.slice
            __opcode
            0
            4)
        (decode_STR_ZA_RI__
          Rv
          Rn
          off4)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11100000000#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1)))) : Bool) : Bool), 2294, (do
        let msz :=
          (BitVec.slice
            __opcode
            22
            2)
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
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
        let Pg :=
          (BitVec.slice
            __opcode
            10
            3)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let off4 :=
          (BitVec.slice
            __opcode
            0
            4)
        (decode_LD1B_ZA_P_RRR__
          msz
          Rm
          V
          Rs
          Pg
          Rn
          off4)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11100000010#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1)))) : Bool) : Bool), 2295, (do
        let msz :=
          (BitVec.slice
            __opcode
            22
            2)
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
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
        let Pg :=
          (BitVec.slice
            __opcode
            10
            3)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let ZAt :=
          (BitVec.slice
            __opcode
            3
            1)
        let off3 :=
          (BitVec.slice
            __opcode
            0
            3)
        (decode_LD1H_ZA_P_RRR__
          msz
          Rm
          V
          Rs
          Pg
          Rn
          ZAt
          off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11100000100#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1)))) : Bool) : Bool), 2296, (do
        let msz :=
          (BitVec.slice
            __opcode
            22
            2)
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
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
        let Pg :=
          (BitVec.slice
            __opcode
            10
            3)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let ZAt :=
          (BitVec.slice
            __opcode
            2
            2)
        let off2 :=
          (BitVec.slice
            __opcode
            0
            2)
        (decode_LD1W_ZA_P_RRR__
          msz
          Rm
          V
          Rs
          Pg
          Rn
          ZAt
          off2)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11100000110#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1)))) : Bool) : Bool), 2297, (do
        let msz :=
          (BitVec.slice
            __opcode
            22
            2)
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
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
        let Pg :=
          (BitVec.slice
            __opcode
            10
            3)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let ZAt :=
          (BitVec.slice
            __opcode
            1
            3)
        let o1 :=
          (BitVec.slice
            __opcode
            0
            1)
        (decode_LD1D_ZA_P_RRR__
          msz
          Rm
          V
          Rs
          Pg
          Rn
          ZAt
          o1)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11100001110#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1)))) : Bool) : Bool), 2298, (do
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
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
        let Pg :=
          (BitVec.slice
            __opcode
            10
            3)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let ZAt :=
          (BitVec.slice
            __opcode
            0
            4)
        (decode_LD1Q_ZA_P_RRR__
          Rm
          V
          Rs
          Pg
          Rn
          ZAt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11100000001#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1)))) : Bool) : Bool), 2299, (do
        let msz :=
          (BitVec.slice
            __opcode
            22
            2)
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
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
        let Pg :=
          (BitVec.slice
            __opcode
            10
            3)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let off4 :=
          (BitVec.slice
            __opcode
            0
            4)
        (decode_ST1B_ZA_P_RRR__
          msz
          Rm
          V
          Rs
          Pg
          Rn
          off4)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11100000011#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1)))) : Bool) : Bool), 2300, (do
        let msz :=
          (BitVec.slice
            __opcode
            22
            2)
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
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
        let Pg :=
          (BitVec.slice
            __opcode
            10
            3)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let ZAt :=
          (BitVec.slice
            __opcode
            3
            1)
        let off3 :=
          (BitVec.slice
            __opcode
            0
            3)
        (decode_ST1H_ZA_P_RRR__
          msz
          Rm
          V
          Rs
          Pg
          Rn
          ZAt
          off3)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11100000101#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1)))) : Bool) : Bool), 2301, (do
        let msz :=
          (BitVec.slice
            __opcode
            22
            2)
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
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
        let Pg :=
          (BitVec.slice
            __opcode
            10
            3)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let ZAt :=
          (BitVec.slice
            __opcode
            2
            2)
        let off2 :=
          (BitVec.slice
            __opcode
            0
            2)
        (decode_ST1W_ZA_P_RRR__
          msz
          Rm
          V
          Rs
          Pg
          Rn
          ZAt
          off2)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11100000111#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1)))) : Bool) : Bool), 2302, (do
        let msz :=
          (BitVec.slice
            __opcode
            22
            2)
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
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
        let Pg :=
          (BitVec.slice
            __opcode
            10
            3)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let ZAt :=
          (BitVec.slice
            __opcode
            1
            3)
        let o1 :=
          (BitVec.slice
            __opcode
            0
            1)
        (decode_ST1D_ZA_P_RRR__
          msz
          Rm
          V
          Rs
          Pg
          Rn
          ZAt
          o1)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11100001111#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1)))) : Bool) : Bool), 2303, (do
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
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
        let Pg :=
          (BitVec.slice
            __opcode
            10
            3)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let ZAt :=
          (BitVec.slice
            __opcode
            0
            4)
        (decode_ST1Q_ZA_P_RRR__
          Rm
          V
          Rs
          Pg
          Rn
          ZAt)
        (pure false))⟩ ]

end
end IsaWitness.Std.Cycle.RegistryV2.Model
