/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Site
public import ArmFull.Fn.M1493

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.exception

def sVESeg19Sites (__opcode : BitVec 32) : List (Site Bool) := [
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x44#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111001#6 : (BitVec 6))))) : Bool) : Bool), 1810, (do
        let size := (BitVec.slice __opcode 22 2)
        let Zm := (BitVec.slice __opcode 16 5)
        let H := (BitVec.slice __opcode 10 1)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_ZIPQ2_Z_ZZ__ size Zm H Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b011110001#9 : (BitVec 9)))) : Bool) : Bool), 1811, (do
        let size := (BitVec.slice __opcode 22 2)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let Vd := (BitVec.slice __opcode 0 5)
        (decode_ANDQV_Z_P_Z__ size Pg Zn Vd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b011101001#9 : (BitVec 9)))) : Bool) : Bool), 1812, (do
        let size := (BitVec.slice __opcode 22 2)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let Vd := (BitVec.slice __opcode 0 5)
        (decode_EORQV_Z_P_Z__ size Pg Zn Vd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b011100001#9 : (BitVec 9)))) : Bool) : Bool), 1813, (do
        let size := (BitVec.slice __opcode 22 2)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let Vd := (BitVec.slice __opcode 0 5)
        (decode_ORQV_Z_P_Z__ size Pg Zn Vd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b000101001#9 : (BitVec 9)))) : Bool) : Bool), 1814, (do
        let size := (BitVec.slice __opcode 22 2)
        let U := (BitVec.slice __opcode 16 1)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let Vd := (BitVec.slice __opcode 0 5)
        (decode_ADDQV_Z_P_Z__ size U Pg Zn Vd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b001100001#9 : (BitVec 9)))) : Bool) : Bool), 1815, (do
        let size := (BitVec.slice __opcode 22 2)
        let U := (BitVec.slice __opcode 16 1)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let Vd := (BitVec.slice __opcode 0 5)
        (decode_SMAXQV_Z_P_Z__ size U Pg Zn Vd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b001101001#9 : (BitVec 9)))) : Bool) : Bool), 1816, (do
        let size := (BitVec.slice __opcode 22 2)
        let U := (BitVec.slice __opcode 16 1)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let Vd := (BitVec.slice __opcode 0 5)
        (decode_UMAXQV_Z_P_Z__ size U Pg Zn Vd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b001110001#9 : (BitVec 9)))) : Bool) : Bool), 1817, (do
        let size := (BitVec.slice __opcode 22 2)
        let U := (BitVec.slice __opcode 16 1)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let Vd := (BitVec.slice __opcode 0 5)
        (decode_SMINQV_Z_P_Z__ size U Pg Zn Vd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b001111001#9 : (BitVec 9)))) : Bool) : Bool), 1818, (do
        let size := (BitVec.slice __opcode 22 2)
        let U := (BitVec.slice __opcode 16 1)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let Vd := (BitVec.slice __opcode 0 5)
        (decode_UMINQV_Z_P_Z__ size U Pg Zn Vd)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 23) (Sail.BitVec.extractLsb __opcode 31 9)) == (0b00000101001010110011100#23 : (BitVec 23))) : Bool) : Bool), 1819, (do
        let Pn := (BitVec.slice __opcode 5 4)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_PMOV_Z_PI_B Pn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 14) (Sail.BitVec.extractLsb __opcode 31 18)) == (0b00000101001011#14 : (BitVec 14))) && ((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 16 9)) == (0x9C#8 : (BitVec 8)))) : Bool) : Bool), 1820, (do
        let i1 := (BitVec.slice __opcode 17 1)
        let Pn := (BitVec.slice __opcode 5 4)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_PMOV_Z_PI_H i1 Pn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 13) (Sail.BitVec.extractLsb __opcode 31 19)) == (0b0000010101101#13 : (BitVec 13))) && ((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 16 9)) == (0x9C#8 : (BitVec 8)))) : Bool) : Bool), 1821, (do
        let i2 := (BitVec.slice __opcode 17 2)
        let Pn := (BitVec.slice __opcode 5 4)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_PMOV_Z_PI_S i2 Pn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b000001011#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 21 19)) == (0b101#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 16 9)) == (0x9C#8 : (BitVec 8))))) : Bool) : Bool), 1822, (do
        let i3h := (BitVec.slice __opcode 22 1)
        let i3l := (BitVec.slice __opcode 17 2)
        let Pn := (BitVec.slice __opcode 5 4)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_PMOV_Z_PI_D i3h i3l Pn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b0000010100101010001110#22 : (BitVec 22))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1)))) : Bool) : Bool), 1823, (do
        let Zn := (BitVec.slice __opcode 5 5)
        let Pd := (BitVec.slice __opcode 0 4)
        (decode_PMOV_P_ZI_B Zn Pd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 14) (Sail.BitVec.extractLsb __opcode 31 18)) == (0b00000101001011#14 : (BitVec 14))) && (((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 16 10)) == (0b0001110#7 : (BitVec 7))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 1824, (do
        let i1 := (BitVec.slice __opcode 17 1)
        let Zn := (BitVec.slice __opcode 5 5)
        let Pd := (BitVec.slice __opcode 0 4)
        (decode_PMOV_P_ZI_H i1 Zn Pd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 13) (Sail.BitVec.extractLsb __opcode 31 19)) == (0b0000010101101#13 : (BitVec 13))) && (((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 16 10)) == (0b0001110#7 : (BitVec 7))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 1825, (do
        let i2 :=
          (BitVec.slice __opcode 17 2)
        let Zn :=
          (BitVec.slice __opcode 5 5)
        let Pd :=
          (BitVec.slice __opcode 0 4)
        (decode_PMOV_P_ZI_S i2 Zn Pd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b000001011#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 21 19)) == (0b101#3 : (BitVec 3))) && (((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 16 10)) == (0b0001110#7 : (BitVec 7))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1)))))) : Bool) : Bool), 1826, (do
        let i3h :=
          (BitVec.slice __opcode 22 1)
        let i3l :=
          (BitVec.slice __opcode 17 2)
        let Zn :=
          (BitVec.slice __opcode 5 5)
        let Pd :=
          (BitVec.slice __opcode 0 4)
        (decode_PMOV_P_ZI_D i3h i3l Zn
          Pd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x25#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0x81C#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (1#1 : (BitVec 1))))) : Bool) : Bool), 1827, (do
        let size :=
          (BitVec.slice __opcode
            22 2)
        let imm2 :=
          (BitVec.slice __opcode 8
            2)
        let PNn :=
          (BitVec.slice __opcode 5
            3)
        let Pd :=
          (BitVec.slice __opcode 0
            4)
        (decode_PEXT_PN_RR__ size
          imm2 PNn Pd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x25#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 13) (Sail.BitVec.extractLsb __opcode 21 9)) == (0b1000000111010#13 : (BitVec 13))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (1#1 : (BitVec 1))))) : Bool) : Bool), 1828, (do
        let size :=
          (BitVec.slice
            __opcode 22 2)
        let i1 :=
          (BitVec.slice
            __opcode 8 1)
        let PNn :=
          (BitVec.slice
            __opcode 5 3)
        let Pd :=
          (BitVec.slice
            __opcode 0 4)
        (decode_PEXT_PP_RR__
          size i1 PNn Pd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x25#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 19) (Sail.BitVec.extractLsb __opcode 21 3)) == (0b1000000111100000010#19 : (BitVec 19)))) : Bool) : Bool), 1829, (do
        let size :=
          (BitVec.slice
            __opcode 22 2)
        let PNd :=
          (BitVec.slice
            __opcode 0 3)
        (decode_PTRUE_PN_I__
          size PNd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x25#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 21 11)) == (0b10000010000#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 9 9)) == (1#1 : (BitVec 1))))) : Bool) : Bool), 1830, (do
        let size :=
          (BitVec.slice
            __opcode
            22 2)
        let vl :=
          (BitVec.slice
            __opcode
            10 1)
        let PNn :=
          (BitVec.slice
            __opcode 5
            4)
        let Rd :=
          (BitVec.slice
            __opcode 0
            5)
        (decode_CNTP_R_PN__
          size vl PNn
          Rd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x25#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 15 14)) == (0b01#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b011#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 4 3)) == (0b10#2 : (BitVec 2))))))) : Bool) : Bool), 1831, (do
        let size :=
          (BitVec.slice
            __opcode
            22 2)
        let Rm :=
          (BitVec.slice
            __opcode
            16 5)
        let vl :=
          (BitVec.slice
            __opcode
            13 1)
        let U :=
          (BitVec.slice
            __opcode
            11 1)
        let lt :=
          (BitVec.slice
            __opcode
            10 1)
        let Rn :=
          (BitVec.slice
            __opcode
            5 5)
        let eq :=
          (BitVec.slice
            __opcode
            3 1)
        let PNd :=
          (BitVec.slice
            __opcode
            0 3)
        (decode_WHILELO_PN_RR__
          size Rm
          vl U lt
          Rn eq
          PNd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x25#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 15 14)) == (0b01#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b011#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 4 3)) == (0b11#2 : (BitVec 2))))))) : Bool) : Bool), 1832, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
        let vl :=
          (BitVec.slice
            __opcode
            13
            1)
        let U :=
          (BitVec.slice
            __opcode
            11
            1)
        let lt :=
          (BitVec.slice
            __opcode
            10
            1)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let eq :=
          (BitVec.slice
            __opcode
            3
            1)
        let PNd :=
          (BitVec.slice
            __opcode
            0
            3)
        (decode_WHILELS_PN_RR__
          size
          Rm
          vl U
          lt
          Rn
          eq
          PNd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x25#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 15 14)) == (0b01#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b001#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 4 3)) == (0b10#2 : (BitVec 2))))))) : Bool) : Bool), 1833, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
        let vl :=
          (BitVec.slice
            __opcode
            13
            1)
        let U :=
          (BitVec.slice
            __opcode
            11
            1)
        let lt :=
          (BitVec.slice
            __opcode
            10
            1)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let eq :=
          (BitVec.slice
            __opcode
            3
            1)
        let PNd :=
          (BitVec.slice
            __opcode
            0
            3)
        (decode_WHILELT_PN_RR__
          size
          Rm
          vl
          U
          lt
          Rn
          eq
          PNd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x25#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 15 14)) == (0b01#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b001#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 4 3)) == (0b11#2 : (BitVec 2))))))) : Bool) : Bool), 1834, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
        let vl :=
          (BitVec.slice
            __opcode
            13
            1)
        let U :=
          (BitVec.slice
            __opcode
            11
            1)
        let lt :=
          (BitVec.slice
            __opcode
            10
            1)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let eq :=
          (BitVec.slice
            __opcode
            3
            1)
        let PNd :=
          (BitVec.slice
            __opcode
            0
            3)
        (decode_WHILELE_PN_RR__
          size
          Rm
          vl
          U
          lt
          Rn
          eq
          PNd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x25#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 15 14)) == (0b01#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b010#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 4 3)) == (0b11#2 : (BitVec 2))))))) : Bool) : Bool), 1835, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
        let vl :=
          (BitVec.slice
            __opcode
            13
            1)
        let U :=
          (BitVec.slice
            __opcode
            11
            1)
        let lt :=
          (BitVec.slice
            __opcode
            10
            1)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let eq :=
          (BitVec.slice
            __opcode
            3
            1)
        let PNd :=
          (BitVec.slice
            __opcode
            0
            3)
        (decode_WHILEHI_PN_RR__
          size
          Rm
          vl
          U
          lt
          Rn
          eq
          PNd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x25#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 15 14)) == (0b01#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b010#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 4 3)) == (0b10#2 : (BitVec 2))))))) : Bool) : Bool), 1836, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
        let vl :=
          (BitVec.slice
            __opcode
            13
            1)
        let U :=
          (BitVec.slice
            __opcode
            11
            1)
        let lt :=
          (BitVec.slice
            __opcode
            10
            1)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let eq :=
          (BitVec.slice
            __opcode
            3
            1)
        let PNd :=
          (BitVec.slice
            __opcode
            0
            3)
        (decode_WHILEHS_PN_RR__
          size
          Rm
          vl
          U
          lt
          Rn
          eq
          PNd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x25#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 15 14)) == (0b01#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b000#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 4 3)) == (0b11#2 : (BitVec 2))))))) : Bool) : Bool), 1837, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
        let vl :=
          (BitVec.slice
            __opcode
            13
            1)
        let U :=
          (BitVec.slice
            __opcode
            11
            1)
        let lt :=
          (BitVec.slice
            __opcode
            10
            1)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let eq :=
          (BitVec.slice
            __opcode
            3
            1)
        let PNd :=
          (BitVec.slice
            __opcode
            0
            3)
        (decode_WHILEGT_PN_RR__
          size
          Rm
          vl
          U
          lt
          Rn
          eq
          PNd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x25#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 15 14)) == (0b01#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b000#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 4 3)) == (0b10#2 : (BitVec 2))))))) : Bool) : Bool), 1838, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
        let vl :=
          (BitVec.slice
            __opcode
            13
            1)
        let U :=
          (BitVec.slice
            __opcode
            11
            1)
        let lt :=
          (BitVec.slice
            __opcode
            10
            1)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let eq :=
          (BitVec.slice
            __opcode
            3
            1)
        let PNd :=
          (BitVec.slice
            __opcode
            0
            3)
        (decode_WHILEGE_PN_RR__
          size
          Rm
          vl
          U
          lt
          Rn
          eq
          PNd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b100001000#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b010#3 : (BitVec 3))))) : Bool) : Bool), 1839, (do
        let xs :=
          (BitVec.slice
            __opcode
            22
            1)
        let Zm :=
          (BitVec.slice
            __opcode
            16
            5)
        let U :=
          (BitVec.slice
            __opcode
            14
            1)
        let ff :=
          (BitVec.slice
            __opcode
            13
            1)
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
        let Zt :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_LD1B_Z_P_BZ_S_x32_unscaled
          xs
          Zm
          U
          ff
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b100001000#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b000#3 : (BitVec 3))))) : Bool) : Bool), 1840, (do
        let xs :=
          (BitVec.slice
            __opcode
            22
            1)
        let Zm :=
          (BitVec.slice
            __opcode
            16
            5)
        let U :=
          (BitVec.slice
            __opcode
            14
            1)
        let ff :=
          (BitVec.slice
            __opcode
            13
            1)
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
        let Zt :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_LD1SB_Z_P_BZ_S_x32_unscaled
          xs
          Zm
          U
          ff
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b100001000#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b011#3 : (BitVec 3))))) : Bool) : Bool), 1841, (do
        let xs :=
          (BitVec.slice
            __opcode
            22
            1)
        let Zm :=
          (BitVec.slice
            __opcode
            16
            5)
        let U :=
          (BitVec.slice
            __opcode
            14
            1)
        let ff :=
          (BitVec.slice
            __opcode
            13
            1)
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
        let Zt :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_LDFF1B_Z_P_BZ_S_x32_unscaled
          xs
          Zm
          U
          ff
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b100001000#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b001#3 : (BitVec 3))))) : Bool) : Bool), 1842, (do
        let xs :=
          (BitVec.slice
            __opcode
            22
            1)
        let Zm :=
          (BitVec.slice
            __opcode
            16
            5)
        let U :=
          (BitVec.slice
            __opcode
            14
            1)
        let ff :=
          (BitVec.slice
            __opcode
            13
            1)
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
        let Zt :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_LDFF1SB_Z_P_BZ_S_x32_unscaled
          xs
          Zm
          U
          ff
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b100001001#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b010#3 : (BitVec 3))))) : Bool) : Bool), 1843, (do
        let xs :=
          (BitVec.slice
            __opcode
            22
            1)
        let Zm :=
          (BitVec.slice
            __opcode
            16
            5)
        let U :=
          (BitVec.slice
            __opcode
            14
            1)
        let ff :=
          (BitVec.slice
            __opcode
            13
            1)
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
        let Zt :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_LD1H_Z_P_BZ_S_x32_unscaled
          xs
          Zm
          U
          ff
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b100001001#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b000#3 : (BitVec 3))))) : Bool) : Bool), 1844, (do
        let xs :=
          (BitVec.slice
            __opcode
            22
            1)
        let Zm :=
          (BitVec.slice
            __opcode
            16
            5)
        let U :=
          (BitVec.slice
            __opcode
            14
            1)
        let ff :=
          (BitVec.slice
            __opcode
            13
            1)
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
        let Zt :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_LD1SH_Z_P_BZ_S_x32_unscaled
          xs
          Zm
          U
          ff
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b100001001#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b011#3 : (BitVec 3))))) : Bool) : Bool), 1845, (do
        let xs :=
          (BitVec.slice
            __opcode
            22
            1)
        let Zm :=
          (BitVec.slice
            __opcode
            16
            5)
        let U :=
          (BitVec.slice
            __opcode
            14
            1)
        let ff :=
          (BitVec.slice
            __opcode
            13
            1)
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
        let Zt :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_LDFF1H_Z_P_BZ_S_x32_unscaled
          xs
          Zm
          U
          ff
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b100001001#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b001#3 : (BitVec 3))))) : Bool) : Bool), 1846, (do
        let xs :=
          (BitVec.slice
            __opcode
            22
            1)
        let Zm :=
          (BitVec.slice
            __opcode
            16
            5)
        let U :=
          (BitVec.slice
            __opcode
            14
            1)
        let ff :=
          (BitVec.slice
            __opcode
            13
            1)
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
        let Zt :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_LDFF1SH_Z_P_BZ_S_x32_unscaled
          xs
          Zm
          U
          ff
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b100001010#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b010#3 : (BitVec 3))))) : Bool) : Bool), 1847, (do
        let xs :=
          (BitVec.slice
            __opcode
            22
            1)
        let Zm :=
          (BitVec.slice
            __opcode
            16
            5)
        let U :=
          (BitVec.slice
            __opcode
            14
            1)
        let ff :=
          (BitVec.slice
            __opcode
            13
            1)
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
        let Zt :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_LD1W_Z_P_BZ_S_x32_unscaled
          xs
          Zm
          U
          ff
          Pg
          Rn
          Zt)
        (pure false))⟩ ]

end
end IsaWitness.Std.Cycle.RegistryV2.Model
