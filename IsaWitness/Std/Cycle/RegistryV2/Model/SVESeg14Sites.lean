/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Site
public import ArmFull.Fn.M1088

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.exception

def sVESeg14Sites (__opcode : BitVec 32) : List (Site Bool) := [
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x44#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b001010100#9 : (BitVec 9)))) : Bool) : Bool), 1624, (do
        let size := (BitVec.slice __opcode 22 2)
        let Q := (BitVec.slice __opcode 19 1)
        let R := (BitVec.slice __opcode 18 1)
        let N := (BitVec.slice __opcode 17 1)
        let U := (BitVec.slice __opcode 16 1)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zm := (BitVec.slice __opcode 5 5)
        let Zdn := (BitVec.slice __opcode 0 5)
        (decode_SQRSHL_Z_P_ZZ__ size Q R N U Pg Zm Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x44#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b001011100#9 : (BitVec 9)))) : Bool) : Bool), 1625, (do
        let size := (BitVec.slice __opcode 22 2)
        let Q := (BitVec.slice __opcode 19 1)
        let R := (BitVec.slice __opcode 18 1)
        let N := (BitVec.slice __opcode 17 1)
        let U := (BitVec.slice __opcode 16 1)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zm := (BitVec.slice __opcode 5 5)
        let Zdn := (BitVec.slice __opcode 0 5)
        (decode_UQRSHL_Z_P_ZZ__ size Q R N U Pg Zm Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x44#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b001100100#9 : (BitVec 9)))) : Bool) : Bool), 1626, (do
        let size := (BitVec.slice __opcode 22 2)
        let Q := (BitVec.slice __opcode 19 1)
        let R := (BitVec.slice __opcode 18 1)
        let N := (BitVec.slice __opcode 17 1)
        let U := (BitVec.slice __opcode 16 1)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zm := (BitVec.slice __opcode 5 5)
        let Zdn := (BitVec.slice __opcode 0 5)
        (decode_SQSHLR_Z_P_ZZ__ size Q R N U Pg Zm Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x44#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b001101100#9 : (BitVec 9)))) : Bool) : Bool), 1627, (do
        let size := (BitVec.slice __opcode 22 2)
        let Q := (BitVec.slice __opcode 19 1)
        let R := (BitVec.slice __opcode 18 1)
        let N := (BitVec.slice __opcode 17 1)
        let U := (BitVec.slice __opcode 16 1)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zm := (BitVec.slice __opcode 5 5)
        let Zdn := (BitVec.slice __opcode 0 5)
        (decode_UQSHLR_Z_P_ZZ__ size Q R N U Pg Zm Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x44#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b000110100#9 : (BitVec 9)))) : Bool) : Bool), 1628, (do
        let size := (BitVec.slice __opcode 22 2)
        let Q := (BitVec.slice __opcode 19 1)
        let R := (BitVec.slice __opcode 18 1)
        let N := (BitVec.slice __opcode 17 1)
        let U := (BitVec.slice __opcode 16 1)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zm := (BitVec.slice __opcode 5 5)
        let Zdn := (BitVec.slice __opcode 0 5)
        (decode_SRSHLR_Z_P_ZZ__ size Q R N U Pg Zm Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x44#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b000111100#9 : (BitVec 9)))) : Bool) : Bool), 1629, (do
        let size := (BitVec.slice __opcode 22 2)
        let Q := (BitVec.slice __opcode 19 1)
        let R := (BitVec.slice __opcode 18 1)
        let N := (BitVec.slice __opcode 17 1)
        let U := (BitVec.slice __opcode 16 1)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zm := (BitVec.slice __opcode 5 5)
        let Zdn := (BitVec.slice __opcode 0 5)
        (decode_URSHLR_Z_P_ZZ__ size Q R N U Pg Zm Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x44#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b001110100#9 : (BitVec 9)))) : Bool) : Bool), 1630, (do
        let size := (BitVec.slice __opcode 22 2)
        let Q := (BitVec.slice __opcode 19 1)
        let R := (BitVec.slice __opcode 18 1)
        let N := (BitVec.slice __opcode 17 1)
        let U := (BitVec.slice __opcode 16 1)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zm := (BitVec.slice __opcode 5 5)
        let Zdn := (BitVec.slice __opcode 0 5)
        (decode_SQRSHLR_Z_P_ZZ__ size Q R N U Pg Zm Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x44#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b001111100#9 : (BitVec 9)))) : Bool) : Bool), 1631, (do
        let size := (BitVec.slice __opcode 22 2)
        let Q := (BitVec.slice __opcode 19 1)
        let R := (BitVec.slice __opcode 18 1)
        let N := (BitVec.slice __opcode 17 1)
        let U := (BitVec.slice __opcode 16 1)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zm := (BitVec.slice __opcode 5 5)
        let Zdn := (BitVec.slice __opcode 0 5)
        (decode_UQRSHLR_Z_P_ZZ__ size Q R N U Pg Zm Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x45#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b011000#6 : (BitVec 6))))) : Bool) : Bool), 1632, (do
        let size := (BitVec.slice __opcode 22 2)
        let Zm := (BitVec.slice __opcode 16 5)
        let S := (BitVec.slice __opcode 12 1)
        let R := (BitVec.slice __opcode 11 1)
        let T := (BitVec.slice __opcode 10 1)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_ADDHNB_Z_ZZ__ size Zm S R T Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x45#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b011001#6 : (BitVec 6))))) : Bool) : Bool), 1633, (do
        let size := (BitVec.slice __opcode 22 2)
        let Zm := (BitVec.slice __opcode 16 5)
        let S := (BitVec.slice __opcode 12 1)
        let R := (BitVec.slice __opcode 11 1)
        let T := (BitVec.slice __opcode 10 1)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_ADDHNT_Z_ZZ__ size Zm S R T Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x45#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b011100#6 : (BitVec 6))))) : Bool) : Bool), 1634, (do
        let size := (BitVec.slice __opcode 22 2)
        let Zm := (BitVec.slice __opcode 16 5)
        let S := (BitVec.slice __opcode 12 1)
        let R := (BitVec.slice __opcode 11 1)
        let T := (BitVec.slice __opcode 10 1)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_SUBHNB_Z_ZZ__ size Zm S R T Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x45#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b011101#6 : (BitVec 6))))) : Bool) : Bool), 1635, (do
        let size := (BitVec.slice __opcode 22 2)
        let Zm := (BitVec.slice __opcode 16 5)
        let S := (BitVec.slice __opcode 12 1)
        let R := (BitVec.slice __opcode 11 1)
        let T := (BitVec.slice __opcode 10 1)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_SUBHNT_Z_ZZ__ size Zm S R T Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x45#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b011010#6 : (BitVec 6))))) : Bool) : Bool), 1636, (do
        let size := (BitVec.slice __opcode 22 2)
        let Zm := (BitVec.slice __opcode 16 5)
        let S := (BitVec.slice __opcode 12 1)
        let R := (BitVec.slice __opcode 11 1)
        let T := (BitVec.slice __opcode 10 1)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_RADDHNB_Z_ZZ__ size Zm S R T Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x45#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b011011#6 : (BitVec 6))))) : Bool) : Bool), 1637, (do
        let size := (BitVec.slice __opcode 22 2)
        let Zm := (BitVec.slice __opcode 16 5)
        let S := (BitVec.slice __opcode 12 1)
        let R := (BitVec.slice __opcode 11 1)
        let T := (BitVec.slice __opcode 10 1)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_RADDHNT_Z_ZZ__ size Zm S R T Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x45#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b011110#6 : (BitVec 6))))) : Bool) : Bool), 1638, (do
        let size :=
          (BitVec.slice __opcode 22 2)
        let Zm := (BitVec.slice __opcode 16 5)
        let S := (BitVec.slice __opcode 12 1)
        let R := (BitVec.slice __opcode 11 1)
        let T := (BitVec.slice __opcode 10 1)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_RSUBHNB_Z_ZZ__ size Zm S R T
          Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x45#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b011111#6 : (BitVec 6))))) : Bool) : Bool), 1639, (do
        let size :=
          (BitVec.slice __opcode 22 2)
        let Zm :=
          (BitVec.slice __opcode 16 5)
        let S :=
          (BitVec.slice __opcode 12 1)
        let R :=
          (BitVec.slice __opcode 11 1)
        let T :=
          (BitVec.slice __opcode 10 1)
        let Zn :=
          (BitVec.slice __opcode 5 5)
        let Zd :=
          (BitVec.slice __opcode 0 5)
        (decode_RSUBHNT_Z_ZZ__ size Zm S R
          T Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x45#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001100#6 : (BitVec 6))))) : Bool) : Bool), 1640, (do
        let size :=
          (BitVec.slice __opcode 22 2)
        let Zm :=
          (BitVec.slice __opcode 16 5)
        let S :=
          (BitVec.slice __opcode 12 1)
        let U :=
          (BitVec.slice __opcode 11 1)
        let T :=
          (BitVec.slice __opcode 10 1)
        let Zn :=
          (BitVec.slice __opcode 5 5)
        let Zd :=
          (BitVec.slice __opcode 0 5)
        (decode_SABDLB_Z_ZZ__ size Zm
          S U T Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x45#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001101#6 : (BitVec 6))))) : Bool) : Bool), 1641, (do
        let size :=
          (BitVec.slice __opcode
            22 2)
        let Zm :=
          (BitVec.slice __opcode
            16 5)
        let S :=
          (BitVec.slice __opcode
            12 1)
        let U :=
          (BitVec.slice __opcode
            11 1)
        let T :=
          (BitVec.slice __opcode
            10 1)
        let Zn :=
          (BitVec.slice __opcode 5
            5)
        let Zd :=
          (BitVec.slice __opcode 0
            5)
        (decode_SABDLT_Z_ZZ__ size
          Zm S U T Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x45#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001110#6 : (BitVec 6))))) : Bool) : Bool), 1642, (do
        let size :=
          (BitVec.slice
            __opcode 22 2)
        let Zm :=
          (BitVec.slice
            __opcode 16 5)
        let S :=
          (BitVec.slice
            __opcode 12 1)
        let U :=
          (BitVec.slice
            __opcode 11 1)
        let T :=
          (BitVec.slice
            __opcode 10 1)
        let Zn :=
          (BitVec.slice
            __opcode 5 5)
        let Zd :=
          (BitVec.slice
            __opcode 0 5)
        (decode_UABDLB_Z_ZZ__
          size Zm S U T Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x45#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001111#6 : (BitVec 6))))) : Bool) : Bool), 1643, (do
        let size :=
          (BitVec.slice
            __opcode 22 2)
        let Zm :=
          (BitVec.slice
            __opcode 16 5)
        let S :=
          (BitVec.slice
            __opcode 12 1)
        let U :=
          (BitVec.slice
            __opcode 11 1)
        let T :=
          (BitVec.slice
            __opcode 10 1)
        let Zn :=
          (BitVec.slice
            __opcode 5 5)
        let Zd :=
          (BitVec.slice
            __opcode 0 5)
        (decode_UABDLT_Z_ZZ__
          size Zm S U T Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x45#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000000#6 : (BitVec 6))))) : Bool) : Bool), 1644, (do
        let size :=
          (BitVec.slice
            __opcode
            22 2)
        let Zm :=
          (BitVec.slice
            __opcode
            16 5)
        let S :=
          (BitVec.slice
            __opcode
            12 1)
        let U :=
          (BitVec.slice
            __opcode
            11 1)
        let T :=
          (BitVec.slice
            __opcode
            10 1)
        let Zn :=
          (BitVec.slice
            __opcode 5
            5)
        let Zd :=
          (BitVec.slice
            __opcode 0
            5)
        (decode_SADDLB_Z_ZZ__
          size Zm S U
          T Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x45#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000001#6 : (BitVec 6))))) : Bool) : Bool), 1645, (do
        let size :=
          (BitVec.slice
            __opcode
            22 2)
        let Zm :=
          (BitVec.slice
            __opcode
            16 5)
        let S :=
          (BitVec.slice
            __opcode
            12 1)
        let U :=
          (BitVec.slice
            __opcode
            11 1)
        let T :=
          (BitVec.slice
            __opcode
            10 1)
        let Zn :=
          (BitVec.slice
            __opcode
            5 5)
        let Zd :=
          (BitVec.slice
            __opcode
            0 5)
        (decode_SADDLT_Z_ZZ__
          size Zm
          S U T Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x45#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000100#6 : (BitVec 6))))) : Bool) : Bool), 1646, (do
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
        let S :=
          (BitVec.slice
            __opcode
            12
            1)
        let U :=
          (BitVec.slice
            __opcode
            11
            1)
        let T :=
          (BitVec.slice
            __opcode
            10
            1)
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
        (decode_SSUBLB_Z_ZZ__
          size
          Zm S
          U T
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x45#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000101#6 : (BitVec 6))))) : Bool) : Bool), 1647, (do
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
        let S :=
          (BitVec.slice
            __opcode
            12
            1)
        let U :=
          (BitVec.slice
            __opcode
            11
            1)
        let T :=
          (BitVec.slice
            __opcode
            10
            1)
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
        (decode_SSUBLT_Z_ZZ__
          size
          Zm
          S
          U
          T
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x45#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000010#6 : (BitVec 6))))) : Bool) : Bool), 1648, (do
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
        let S :=
          (BitVec.slice
            __opcode
            12
            1)
        let U :=
          (BitVec.slice
            __opcode
            11
            1)
        let T :=
          (BitVec.slice
            __opcode
            10
            1)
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
        (decode_UADDLB_Z_ZZ__
          size
          Zm
          S
          U
          T
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x45#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000011#6 : (BitVec 6))))) : Bool) : Bool), 1649, (do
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
        let S :=
          (BitVec.slice
            __opcode
            12
            1)
        let U :=
          (BitVec.slice
            __opcode
            11
            1)
        let T :=
          (BitVec.slice
            __opcode
            10
            1)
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
        (decode_UADDLT_Z_ZZ__
          size
          Zm
          S
          U
          T
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x45#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000110#6 : (BitVec 6))))) : Bool) : Bool), 1650, (do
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
        let S :=
          (BitVec.slice
            __opcode
            12
            1)
        let U :=
          (BitVec.slice
            __opcode
            11
            1)
        let T :=
          (BitVec.slice
            __opcode
            10
            1)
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
        (decode_USUBLB_Z_ZZ__
          size
          Zm
          S
          U
          T
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x45#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000111#6 : (BitVec 6))))) : Bool) : Bool), 1651, (do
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
        let S :=
          (BitVec.slice
            __opcode
            12
            1)
        let U :=
          (BitVec.slice
            __opcode
            11
            1)
        let T :=
          (BitVec.slice
            __opcode
            10
            1)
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
        (decode_USUBLT_Z_ZZ__
          size
          Zm
          S
          U
          T
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x45#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b100000#6 : (BitVec 6))))) : Bool) : Bool), 1652, (do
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
        let S :=
          (BitVec.slice
            __opcode
            11
            1)
        let tb :=
          (BitVec.slice
            __opcode
            10
            1)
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
        (decode_SADDLBT_Z_ZZ__
          size
          Zm
          S
          tb
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x45#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b100010#6 : (BitVec 6))))) : Bool) : Bool), 1653, (do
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
        let S :=
          (BitVec.slice
            __opcode
            11
            1)
        let tb :=
          (BitVec.slice
            __opcode
            10
            1)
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
        (decode_SSUBLBT_Z_ZZ__
          size
          Zm
          S
          tb
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x45#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b100011#6 : (BitVec 6))))) : Bool) : Bool), 1654, (do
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
        let S :=
          (BitVec.slice
            __opcode
            11
            1)
        let tb :=
          (BitVec.slice
            __opcode
            10
            1)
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
        (decode_SSUBLTB_Z_ZZ__
          size
          Zm
          S
          tb
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x45#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 21 11)) == (0b00000011011#11 : (BitVec 11)))) : Bool) : Bool), 1655, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let rot :=
          (BitVec.slice
            __opcode
            10
            1)
        let Zm :=
          (BitVec.slice
            __opcode
            5
            5)
        let Zdn :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_CADD_Z_ZZ__
          size
          rot
          Zm
          Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x45#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 21 11)) == (0b00000111011#11 : (BitVec 11)))) : Bool) : Bool), 1656, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let rot :=
          (BitVec.slice
            __opcode
            10
            1)
        let Zm :=
          (BitVec.slice
            __opcode
            5
            5)
        let Zdn :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_SQCADD_Z_ZZ__
          size
          rot
          Zm
          Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x44#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0x2#4 : (BitVec 4))))) : Bool) : Bool), 1657, (do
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
        let rot :=
          (BitVec.slice
            __opcode
            10
            2)
        let Zn :=
          (BitVec.slice
            __opcode
            5
            5)
        let Zda :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_CMLA_Z_ZZZ__
          size
          Zm
          rot
          Zn
          Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01000100101#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0x6#4 : (BitVec 4)))) : Bool) : Bool), 1658, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let i2 :=
          (BitVec.slice
            __opcode
            19
            2)
        let Zm :=
          (BitVec.slice
            __opcode
            16
            3)
        let rot :=
          (BitVec.slice
            __opcode
            10
            2)
        let Zn :=
          (BitVec.slice
            __opcode
            5
            5)
        let Zda :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_CMLA_Z_ZZZi_H
          size
          i2
          Zm
          rot
          Zn
          Zda)
        (pure false))⟩ ]

end
end IsaWitness.Std.Cycle.RegistryV2.Model
