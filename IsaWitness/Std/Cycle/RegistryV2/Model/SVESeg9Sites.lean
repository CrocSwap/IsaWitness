/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Site
public import ArmFull.Fn.M1113

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.exception

def sVESeg9Sites (__opcode : BitVec 32) : List (Site Bool) := [
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b00000101101#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000000#6 : (BitVec 6)))) : Bool) : Bool), 1423, (do
        let Zm := (BitVec.slice __opcode 16 5)
        let H := (BitVec.slice __opcode 10 1)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_ZIP1_Z_ZZ_Q Zm H Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b00000101101#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000001#6 : (BitVec 6)))) : Bool) : Bool), 1424, (do
        let Zm := (BitVec.slice __opcode 16 5)
        let H := (BitVec.slice __opcode 10 1)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_ZIP2_Z_ZZ_Q Zm H Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b00000101101#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000010#6 : (BitVec 6)))) : Bool) : Bool), 1425, (do
        let Zm := (BitVec.slice __opcode 16 5)
        let H := (BitVec.slice __opcode 10 1)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_UZP1_Z_ZZ_Q Zm H Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b00000101101#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000011#6 : (BitVec 6)))) : Bool) : Bool), 1426, (do
        let Zm := (BitVec.slice __opcode 16 5)
        let H := (BitVec.slice __opcode 10 1)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_UZP2_Z_ZZ_Q Zm H Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x05#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b110000101#9 : (BitVec 9)))) : Bool) : Bool), 1427, (do
        let size := (BitVec.slice __opcode 22 2)
        let B := (BitVec.slice __opcode 16 1)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zm := (BitVec.slice __opcode 5 5)
        let Rdn := (BitVec.slice __opcode 0 5)
        (decode_CLASTA_R_P_Z__ size B Pg Zm Rdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x05#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b110001101#9 : (BitVec 9)))) : Bool) : Bool), 1428, (do
        let size := (BitVec.slice __opcode 22 2)
        let B := (BitVec.slice __opcode 16 1)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zm := (BitVec.slice __opcode 5 5)
        let Rdn := (BitVec.slice __opcode 0 5)
        (decode_CLASTB_R_P_Z__ size B Pg Zm Rdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x05#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b101010100#9 : (BitVec 9)))) : Bool) : Bool), 1429, (do
        let size := (BitVec.slice __opcode 22 2)
        let B := (BitVec.slice __opcode 16 1)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zm := (BitVec.slice __opcode 5 5)
        let Vdn := (BitVec.slice __opcode 0 5)
        (decode_CLASTA_V_P_Z__ size B Pg Zm Vdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x05#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b101011100#9 : (BitVec 9)))) : Bool) : Bool), 1430, (do
        let size := (BitVec.slice __opcode 22 2)
        let B := (BitVec.slice __opcode 16 1)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zm := (BitVec.slice __opcode 5 5)
        let Vdn := (BitVec.slice __opcode 0 5)
        (decode_CLASTB_V_P_Z__ size B Pg Zm Vdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x05#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b101000100#9 : (BitVec 9)))) : Bool) : Bool), 1431, (do
        let size := (BitVec.slice __opcode 22 2)
        let B := (BitVec.slice __opcode 16 1)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zm := (BitVec.slice __opcode 5 5)
        let Zdn := (BitVec.slice __opcode 0 5)
        (decode_CLASTA_Z_P_ZZ__ size B Pg Zm Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x05#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b101001100#9 : (BitVec 9)))) : Bool) : Bool), 1432, (do
        let size := (BitVec.slice __opcode 22 2)
        let B := (BitVec.slice __opcode 16 1)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zm := (BitVec.slice __opcode 5 5)
        let Zdn := (BitVec.slice __opcode 0 5)
        (decode_CLASTB_Z_P_ZZ__ size B Pg Zm Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x05#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b100001100#9 : (BitVec 9)))) : Bool) : Bool), 1433, (do
        let size := (BitVec.slice __opcode 22 2)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_COMPACT_Z_P_Z__ size Pg Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x05#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b101100100#9 : (BitVec 9)))) : Bool) : Bool), 1434, (do
        let size := (BitVec.slice __opcode 22 2)
        let Pv := (BitVec.slice __opcode 10 3)
        let Zm := (BitVec.slice __opcode 5 5)
        let Zdn := (BitVec.slice __opcode 0 5)
        (decode_SPLICE_Z_P_ZZ_Des size Pv Zm Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x05#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b101101100#9 : (BitVec 9)))) : Bool) : Bool), 1435, (do
        let size := (BitVec.slice __opcode 22 2)
        let Pv := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_SPLICE_Z_P_ZZ_Con size Pv Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b00000101001#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b000#3 : (BitVec 3)))) : Bool) : Bool), 1436, (do
        let imm8h := (BitVec.slice __opcode 16 5)
        let imm8l := (BitVec.slice __opcode 10 3)
        let Zm := (BitVec.slice __opcode 5 5)
        let Zdn := (BitVec.slice __opcode 0 5)
        (decode_EXT_Z_ZI_Des imm8h imm8l Zm Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b00000101011#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b000#3 : (BitVec 3)))) : Bool) : Bool), 1437, (do
        let imm8h :=
          (BitVec.slice __opcode 16 5)
        let imm8l :=
          (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_EXT_Z_ZI_Con imm8h imm8l Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x05#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b101000101#9 : (BitVec 9)))) : Bool) : Bool), 1438, (do
        let size :=
          (BitVec.slice __opcode 22 2)
        let Pg :=
          (BitVec.slice __opcode 10 3)
        let Rn :=
          (BitVec.slice __opcode 5 5)
        let Zd :=
          (BitVec.slice __opcode 0 5)
        (decode_CPY_Z_P_R__ size Pg Rn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x05#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b100000100#9 : (BitVec 9)))) : Bool) : Bool), 1439, (do
        let size :=
          (BitVec.slice __opcode 22 2)
        let Pg :=
          (BitVec.slice __opcode 10 3)
        let Vn :=
          (BitVec.slice __opcode 5 5)
        let Zd :=
          (BitVec.slice __opcode 0 5)
        (decode_CPY_Z_P_V__ size Pg Vn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x05#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001000#6 : (BitVec 6))))) : Bool) : Bool), 1440, (do
        let imm2 :=
          (BitVec.slice __opcode
            22 2)
        let tsz :=
          (BitVec.slice __opcode
            16 5)
        let Zn :=
          (BitVec.slice __opcode 5
            5)
        let Zd :=
          (BitVec.slice __opcode 0
            5)
        (decode_DUP_Z_Zi__ imm2
          tsz Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x05#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0x80E#12 : (BitVec 12)))) : Bool) : Bool), 1441, (do
        let size :=
          (BitVec.slice
            __opcode 22 2)
        let Rn :=
          (BitVec.slice
            __opcode 5 5)
        let Zd :=
          (BitVec.slice
            __opcode 0 5)
        (decode_DUP_Z_R__ size
          Rn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x05#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b100000101#9 : (BitVec 9)))) : Bool) : Bool), 1442, (do
        let size :=
          (BitVec.slice
            __opcode 22 2)
        let B :=
          (BitVec.slice
            __opcode 16 1)
        let Pg :=
          (BitVec.slice
            __opcode 10 3)
        let Zn :=
          (BitVec.slice
            __opcode 5 5)
        let Rd :=
          (BitVec.slice
            __opcode 0 5)
        (decode_LASTA_R_P_Z__
          size B Pg Zn Rd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x05#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b100001101#9 : (BitVec 9)))) : Bool) : Bool), 1443, (do
        let size :=
          (BitVec.slice
            __opcode
            22 2)
        let B :=
          (BitVec.slice
            __opcode
            16 1)
        let Pg :=
          (BitVec.slice
            __opcode
            10 3)
        let Zn :=
          (BitVec.slice
            __opcode 5
            5)
        let Rd :=
          (BitVec.slice
            __opcode 0
            5)
        (decode_LASTB_R_P_Z__
          size B Pg Zn
          Rd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x05#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b100010100#9 : (BitVec 9)))) : Bool) : Bool), 1444, (do
        let size :=
          (BitVec.slice
            __opcode
            22 2)
        let B :=
          (BitVec.slice
            __opcode
            16 1)
        let Pg :=
          (BitVec.slice
            __opcode
            10 3)
        let Zn :=
          (BitVec.slice
            __opcode
            5 5)
        let Vd :=
          (BitVec.slice
            __opcode
            0 5)
        (decode_LASTA_V_P_Z__
          size B
          Pg Zn Vd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x05#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b100011100#9 : (BitVec 9)))) : Bool) : Bool), 1445, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let B :=
          (BitVec.slice
            __opcode
            16
            1)
        let Pg :=
          (BitVec.slice
            __opcode
            10
            3)
        let Zn :=
          (BitVec.slice
            __opcode
            5
            5)
        let Vd :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_LASTB_V_P_Z__
          size
          B Pg
          Zn
          Vd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 23) (Sail.BitVec.extractLsb __opcode 31 9)) == (0b00000101001100000100000#23 : (BitVec 23))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1)))) : Bool) : Bool), 1446, (do
        let H :=
          (BitVec.slice
            __opcode
            16
            1)
        let Pn :=
          (BitVec.slice
            __opcode
            5
            4)
        let Pd :=
          (BitVec.slice
            __opcode
            0
            4)
        (decode_PUNPKLO_P_P__
          H
          Pn
          Pd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 23) (Sail.BitVec.extractLsb __opcode 31 9)) == (0b00000101001100010100000#23 : (BitVec 23))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1)))) : Bool) : Bool), 1447, (do
        let H :=
          (BitVec.slice
            __opcode
            16
            1)
        let Pn :=
          (BitVec.slice
            __opcode
            5
            4)
        let Pd :=
          (BitVec.slice
            __opcode
            0
            4)
        (decode_PUNPKHI_P_P__
          H
          Pn
          Pd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x05#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b100110100#9 : (BitVec 9)))) : Bool) : Bool), 1448, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let Pg :=
          (BitVec.slice
            __opcode
            10
            3)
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
        (decode_REVW_Z_Z__
          size
          Pg
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x05#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b100101100#9 : (BitVec 9)))) : Bool) : Bool), 1449, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let Pg :=
          (BitVec.slice
            __opcode
            10
            3)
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
        (decode_REVH_Z_Z__
          size
          Pg
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x05#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b100100100#9 : (BitVec 9)))) : Bool) : Bool), 1450, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let Pg :=
          (BitVec.slice
            __opcode
            10
            3)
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
        (decode_REVB_Z_Z__
          size
          Pg
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x05#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0xC8E#12 : (BitVec 12)))) : Bool) : Bool), 1451, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let U :=
          (BitVec.slice
            __opcode
            17
            1)
        let H :=
          (BitVec.slice
            __opcode
            16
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
        (decode_UUNPKLO_Z_Z__
          size
          U
          H
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x05#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0xCCE#12 : (BitVec 12)))) : Bool) : Bool), 1452, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let U :=
          (BitVec.slice
            __opcode
            17
            1)
        let H :=
          (BitVec.slice
            __opcode
            16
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
        (decode_UUNPKHI_Z_Z__
          size
          U
          H
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x05#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0xC0E#12 : (BitVec 12)))) : Bool) : Bool), 1453, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let U :=
          (BitVec.slice
            __opcode
            17
            1)
        let H :=
          (BitVec.slice
            __opcode
            16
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
        (decode_SUNPKLO_Z_Z__
          size
          U
          H
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x05#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0xC4E#12 : (BitVec 12)))) : Bool) : Bool), 1454, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let U :=
          (BitVec.slice
            __opcode
            17
            1)
        let H :=
          (BitVec.slice
            __opcode
            16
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
        (decode_SUNPKHI_Z_Z__
          size
          U
          H
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((__opcode == 0b00100101001011001001000000000000#32) : Bool) : Bool), 1455, (do
        (decode_SETFFR_F__
          ())
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x25#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0x638#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 1456, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let S :=
          (BitVec.slice
            __opcode
            16
            1)
        let pattern :=
          (BitVec.slice
            __opcode
            5
            5)
        let Pd :=
          (BitVec.slice
            __opcode
            0
            4)
        (decode_PTRUE_P_S__
          size
          S
          pattern
          Pd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x25#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0x678#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 1457, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let S :=
          (BitVec.slice
            __opcode
            16
            1)
        let pattern :=
          (BitVec.slice
            __opcode
            5
            5)
        let Pd :=
          (BitVec.slice
            __opcode
            0
            4)
        (decode_PTRUES_P_S__
          size
          S
          pattern
          Pd)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 28) (Sail.BitVec.extractLsb __opcode 31 4)) == (0x2518E40#28 : (BitVec 28))) : Bool) : Bool), 1458, (do
        let S :=
          (BitVec.slice
            __opcode
            22
            1)
        let Pd :=
          (BitVec.slice
            __opcode
            0
            4)
        (decode_PFALSE_P__
          S
          Pd)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 28) (Sail.BitVec.extractLsb __opcode 31 4)) == (0x2519F00#28 : (BitVec 28))) : Bool) : Bool), 1459, (do
        let S :=
          (BitVec.slice
            __opcode
            22
            1)
        let Pd :=
          (BitVec.slice
            __opcode
            0
            4)
        (decode_RDFFR_P_F__
          S
          Pd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 23) (Sail.BitVec.extractLsb __opcode 31 9)) == (0b00100101001010001001000#23 : (BitVec 23))) && ((Sail.BitVec.castWidth (m := 5) (Sail.BitVec.extractLsb __opcode 4 0)) == (0b00000#5 : (BitVec 5)))) : Bool) : Bool), 1460, (do
        let Pn :=
          (BitVec.slice
            __opcode
            5
            4)
        (decode_WRFFR_F_P__
          Pn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 23) (Sail.BitVec.extractLsb __opcode 31 9)) == (0b00100101000110001111000#23 : (BitVec 23))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1)))) : Bool) : Bool), 1461, (do
        let S :=
          (BitVec.slice
            __opcode
            22
            1)
        let Pg :=
          (BitVec.slice
            __opcode
            5
            4)
        let Pd :=
          (BitVec.slice
            __opcode
            0
            4)
        (decode_RDFFR_P_P_F__
          S
          Pg
          Pd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 23) (Sail.BitVec.extractLsb __opcode 31 9)) == (0b00100101010110001111000#23 : (BitVec 23))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1)))) : Bool) : Bool), 1462, (do
        let S :=
          (BitVec.slice
            __opcode
            22
            1)
        let Pg :=
          (BitVec.slice
            __opcode
            5
            4)
        let Pd :=
          (BitVec.slice
            __opcode
            0
            4)
        (decode_RDFFRS_P_P_F__
          S
          Pg
          Pd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 18) (Sail.BitVec.extractLsb __opcode 31 14)) == (0b001001010101000011#18 : (BitVec 18))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 9 9)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 5) (Sail.BitVec.extractLsb __opcode 4 0)) == (0b00000#5 : (BitVec 5))))) : Bool) : Bool), 1463, (do
        let S :=
          (BitVec.slice
            __opcode
            22
            1)
        let Pg :=
          (BitVec.slice
            __opcode
            10
            4)
        let Pn :=
          (BitVec.slice
            __opcode
            5
            4)
        (decode_PTEST__P_P__
          S
          Pg
          Pn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 18) (Sail.BitVec.extractLsb __opcode 31 14)) == (0b001001010001000001#18 : (BitVec 18))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 9 9)) == (0#1 : (BitVec 1)))) : Bool) : Bool), 1464, (do
        let B :=
          (BitVec.slice
            __opcode
            23
            1)
        let S :=
          (BitVec.slice
            __opcode
            22
            1)
        let Pg :=
          (BitVec.slice
            __opcode
            10
            4)
        let Pn :=
          (BitVec.slice
            __opcode
            5
            4)
        let M :=
          (BitVec.slice
            __opcode
            4
            1)
        let Pd :=
          (BitVec.slice
            __opcode
            0
            4)
        (decode_BRKA_P_P_P__
          B
          S
          Pg
          Pn
          M
          Pd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 18) (Sail.BitVec.extractLsb __opcode 31 14)) == (0b001001010101000001#18 : (BitVec 18))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 9 9)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 1465, (do
        let B :=
          (BitVec.slice
            __opcode
            23
            1)
        let S :=
          (BitVec.slice
            __opcode
            22
            1)
        let Pg :=
          (BitVec.slice
            __opcode
            10
            4)
        let Pn :=
          (BitVec.slice
            __opcode
            5
            4)
        let M :=
          (BitVec.slice
            __opcode
            4
            1)
        let Pd :=
          (BitVec.slice
            __opcode
            0
            4)
        (decode_BRKAS_P_P_P_Z
          B
          S
          Pg
          Pn
          M
          Pd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 18) (Sail.BitVec.extractLsb __opcode 31 14)) == (0b001001011001000001#18 : (BitVec 18))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 9 9)) == (0#1 : (BitVec 1)))) : Bool) : Bool), 1466, (do
        let B :=
          (BitVec.slice
            __opcode
            23
            1)
        let S :=
          (BitVec.slice
            __opcode
            22
            1)
        let Pg :=
          (BitVec.slice
            __opcode
            10
            4)
        let Pn :=
          (BitVec.slice
            __opcode
            5
            4)
        let M :=
          (BitVec.slice
            __opcode
            4
            1)
        let Pd :=
          (BitVec.slice
            __opcode
            0
            4)
        (decode_BRKB_P_P_P__
          B
          S
          Pg
          Pn
          M
          Pd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 18) (Sail.BitVec.extractLsb __opcode 31 14)) == (0b001001011101000001#18 : (BitVec 18))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 9 9)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 1467, (do
        let B :=
          (BitVec.slice
            __opcode
            23
            1)
        let S :=
          (BitVec.slice
            __opcode
            22
            1)
        let Pg :=
          (BitVec.slice
            __opcode
            10
            4)
        let Pn :=
          (BitVec.slice
            __opcode
            5
            4)
        let M :=
          (BitVec.slice
            __opcode
            4
            1)
        let Pd :=
          (BitVec.slice
            __opcode
            0
            4)
        (decode_BRKBS_P_P_P_Z
          B
          S
          Pg
          Pn
          M
          Pd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0x250#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 15 14)) == (0b01#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 9 9)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1)))))) : Bool) : Bool), 1468, (do
        let S :=
          (BitVec.slice
            __opcode
            22
            1)
        let Pm :=
          (BitVec.slice
            __opcode
            16
            4)
        let Pg :=
          (BitVec.slice
            __opcode
            10
            4)
        let Pn :=
          (BitVec.slice
            __opcode
            5
            4)
        let Pd :=
          (BitVec.slice
            __opcode
            0
            4)
        (decode_AND_P_P_PP_Z
          S
          Pm
          Pg
          Pn
          Pd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0x254#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 15 14)) == (0b01#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 9 9)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1)))))) : Bool) : Bool), 1469, (do
        let S :=
          (BitVec.slice
            __opcode
            22
            1)
        let Pm :=
          (BitVec.slice
            __opcode
            16
            4)
        let Pg :=
          (BitVec.slice
            __opcode
            10
            4)
        let Pn :=
          (BitVec.slice
            __opcode
            5
            4)
        let Pd :=
          (BitVec.slice
            __opcode
            0
            4)
        (decode_ANDS_P_P_PP_Z
          S
          Pm
          Pg
          Pn
          Pd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0x250#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 15 14)) == (0b01#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 9 9)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (1#1 : (BitVec 1)))))) : Bool) : Bool), 1470, (do
        let S :=
          (BitVec.slice
            __opcode
            22
            1)
        let Pm :=
          (BitVec.slice
            __opcode
            16
            4)
        let Pg :=
          (BitVec.slice
            __opcode
            10
            4)
        let Pn :=
          (BitVec.slice
            __opcode
            5
            4)
        let Pd :=
          (BitVec.slice
            __opcode
            0
            4)
        (decode_BIC_P_P_PP_Z
          S
          Pm
          Pg
          Pn
          Pd)
        (pure false))⟩ ]

end
end IsaWitness.Std.Cycle.RegistryV2.Model
