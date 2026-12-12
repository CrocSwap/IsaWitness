/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Site
public import ArmFull.Fn.M1112

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.exception

def sVESeg8Sites (__opcode : BitVec 32) : List (Site Bool) := [
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b010000101#9 : (BitVec 9)))) : Bool) : Bool), 1379, (do
        let size := (BitVec.slice __opcode 22 2)
        let U := (BitVec.slice __opcode 16 1)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_SXTB_Z_P_Z__ size U Pg Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b010010101#9 : (BitVec 9)))) : Bool) : Bool), 1380, (do
        let size := (BitVec.slice __opcode 22 2)
        let U := (BitVec.slice __opcode 16 1)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_SXTH_Z_P_Z__ size U Pg Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b010100101#9 : (BitVec 9)))) : Bool) : Bool), 1381, (do
        let size := (BitVec.slice __opcode 22 2)
        let U := (BitVec.slice __opcode 16 1)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_SXTW_Z_P_Z__ size U Pg Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b011010001#9 : (BitVec 9)))) : Bool) : Bool), 1382, (do
        let size := (BitVec.slice __opcode 22 2)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let Vd := (BitVec.slice __opcode 0 5)
        (decode_ANDV_R_P_Z__ size Pg Zn Vd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b011001001#9 : (BitVec 9)))) : Bool) : Bool), 1383, (do
        let size := (BitVec.slice __opcode 22 2)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let Vd := (BitVec.slice __opcode 0 5)
        (decode_EORV_R_P_Z__ size Pg Zn Vd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b011000001#9 : (BitVec 9)))) : Bool) : Bool), 1384, (do
        let size := (BitVec.slice __opcode 22 2)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let Vd := (BitVec.slice __opcode 0 5)
        (decode_ORV_R_P_Z__ size Pg Zn Vd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b000000001#9 : (BitVec 9)))) : Bool) : Bool), 1385, (do
        let size := (BitVec.slice __opcode 22 2)
        let U := (BitVec.slice __opcode 16 1)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let Vd := (BitVec.slice __opcode 0 5)
        (decode_SADDV_R_P_Z__ size U Pg Zn Vd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b000001001#9 : (BitVec 9)))) : Bool) : Bool), 1386, (do
        let size := (BitVec.slice __opcode 22 2)
        let U := (BitVec.slice __opcode 16 1)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let Vd := (BitVec.slice __opcode 0 5)
        (decode_UADDV_R_P_Z__ size U Pg Zn Vd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b001001001#9 : (BitVec 9)))) : Bool) : Bool), 1387, (do
        let size := (BitVec.slice __opcode 22 2)
        let U := (BitVec.slice __opcode 16 1)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let Vd := (BitVec.slice __opcode 0 5)
        (decode_UMAXV_R_P_Z__ size U Pg Zn Vd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b001000001#9 : (BitVec 9)))) : Bool) : Bool), 1388, (do
        let size := (BitVec.slice __opcode 22 2)
        let U := (BitVec.slice __opcode 16 1)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let Vd := (BitVec.slice __opcode 0 5)
        (decode_SMAXV_R_P_Z__ size U Pg Zn Vd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b001011001#9 : (BitVec 9)))) : Bool) : Bool), 1389, (do
        let size := (BitVec.slice __opcode 22 2)
        let U := (BitVec.slice __opcode 16 1)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let Vd := (BitVec.slice __opcode 0 5)
        (decode_UMINV_R_P_Z__ size U Pg Zn Vd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b001010001#9 : (BitVec 9)))) : Bool) : Bool), 1390, (do
        let size := (BitVec.slice __opcode 22 2)
        let U := (BitVec.slice __opcode 16 1)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let Vd := (BitVec.slice __opcode 0 5)
        (decode_SMINV_R_P_Z__ size U Pg Zn Vd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b010000#6 : (BitVec 6))))) : Bool) : Bool), 1391, (do
        let size := (BitVec.slice __opcode 22 2)
        let imm5b := (BitVec.slice __opcode 16 5)
        let imm5 := (BitVec.slice __opcode 5 5)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_INDEX_Z_II__ size imm5b imm5 Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b010010#6 : (BitVec 6))))) : Bool) : Bool), 1392, (do
        let size := (BitVec.slice __opcode 22 2)
        let Rm := (BitVec.slice __opcode 16 5)
        let imm5 := (BitVec.slice __opcode 5 5)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_INDEX_Z_IR__ size Rm imm5 Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b010001#6 : (BitVec 6))))) : Bool) : Bool), 1393, (do
        let size :=
          (BitVec.slice __opcode 22 2)
        let imm5 :=
          (BitVec.slice __opcode 16 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_INDEX_Z_RI__ size imm5 Rn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b010011#6 : (BitVec 6))))) : Bool) : Bool), 1394, (do
        let size :=
          (BitVec.slice __opcode 22 2)
        let Rm :=
          (BitVec.slice __opcode 16 5)
        let Rn :=
          (BitVec.slice __opcode 5 5)
        let Zd :=
          (BitVec.slice __opcode 0 5)
        (decode_INDEX_Z_RR__ size Rm Rn Zd)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 14) (Sail.BitVec.extractLsb __opcode 31 18)) == (0b00000101100000#14 : (BitVec 14))) : Bool) : Bool), 1395, (do
        let imm13 :=
          (BitVec.slice __opcode 5 13)
        let Zdn :=
          (BitVec.slice __opcode 0 5)
        (decode_AND_Z_ZI__ imm13 Zdn)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 14) (Sail.BitVec.extractLsb __opcode 31 18)) == (0b00000101010000#14 : (BitVec 14))) : Bool) : Bool), 1396, (do
        let imm13 :=
          (BitVec.slice __opcode 5
            13)
        let Zdn :=
          (BitVec.slice __opcode 0
            5)
        (decode_EOR_Z_ZI__ imm13
          Zdn)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 14) (Sail.BitVec.extractLsb __opcode 31 18)) == (0b00000101000000#14 : (BitVec 14))) : Bool) : Bool), 1397, (do
        let imm13 :=
          (BitVec.slice
            __opcode 5 13)
        let Zdn :=
          (BitVec.slice
            __opcode 0 5)
        (decode_ORR_Z_ZI__
          imm13 Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b110#3 : (BitVec 3))))) : Bool) : Bool), 1398, (do
        let size :=
          (BitVec.slice
            __opcode 22 2)
        let Zm :=
          (BitVec.slice
            __opcode 16 5)
        let op :=
          (BitVec.slice
            __opcode 13 1)
        let Pg :=
          (BitVec.slice
            __opcode 10 3)
        let Za :=
          (BitVec.slice
            __opcode 5 5)
        let Zdn :=
          (BitVec.slice
            __opcode 0 5)
        (decode_MAD_Z_P_ZZZ__
          size Zm op Pg Za
          Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b111#3 : (BitVec 3))))) : Bool) : Bool), 1399, (do
        let size :=
          (BitVec.slice
            __opcode
            22 2)
        let Zm :=
          (BitVec.slice
            __opcode
            16 5)
        let op :=
          (BitVec.slice
            __opcode
            13 1)
        let Pg :=
          (BitVec.slice
            __opcode
            10 3)
        let Za :=
          (BitVec.slice
            __opcode 5
            5)
        let Zdn :=
          (BitVec.slice
            __opcode 0
            5)
        (decode_MSB_Z_P_ZZZ__
          size Zm op
          Pg Za Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b010#3 : (BitVec 3))))) : Bool) : Bool), 1400, (do
        let size :=
          (BitVec.slice
            __opcode
            22 2)
        let Zm :=
          (BitVec.slice
            __opcode
            16 5)
        let op :=
          (BitVec.slice
            __opcode
            13 1)
        let Pg :=
          (BitVec.slice
            __opcode
            10 3)
        let Zn :=
          (BitVec.slice
            __opcode
            5 5)
        let Zda :=
          (BitVec.slice
            __opcode
            0 5)
        (decode_MLA_Z_P_ZZZ__
          size Zm
          op Pg Zn
          Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b011#3 : (BitVec 3))))) : Bool) : Bool), 1401, (do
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
        let op :=
          (BitVec.slice
            __opcode
            13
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
        let Zda :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_MLS_Z_P_ZZZ__
          size
          Zm
          op
          Pg
          Zn
          Zda)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b0000010000100000101111#22 : (BitVec 22))) : Bool) : Bool), 1402, (do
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
        (decode_MOVPRFX_Z_Z__
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 5) (Sail.BitVec.extractLsb __opcode 21 17)) == (0b01000#5 : (BitVec 5))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b001#3 : (BitVec 3))))) : Bool) : Bool), 1403, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let M :=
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
        let Zd :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_MOVPRFX_Z_P_Z__
          size
          M
          Pg
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x25#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 21 14)) == (0x82#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 9 9)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 1404, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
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
        let Rd :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_CNTP_R_P_P__
          size
          Pg
          Pn
          Rd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x05#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 13) (Sail.BitVec.extractLsb __opcode 21 9)) == (0b1101000100000#13 : (BitVec 13))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 1405, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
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
        (decode_REV_P_P__
          size
          Pn
          Pd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x05#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 21 20)) == (0b10#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 15 9)) == (0b0101000#7 : (BitVec 7))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1)))))) : Bool) : Bool), 1406, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let Pm :=
          (BitVec.slice
            __opcode
            16
            4)
        let H :=
          (BitVec.slice
            __opcode
            10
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
        (decode_TRN1_P_PP__
          size
          Pm
          H
          Pn
          Pd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x05#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 21 20)) == (0b10#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 15 9)) == (0b0101010#7 : (BitVec 7))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1)))))) : Bool) : Bool), 1407, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let Pm :=
          (BitVec.slice
            __opcode
            16
            4)
        let H :=
          (BitVec.slice
            __opcode
            10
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
        (decode_TRN2_P_PP__
          size
          Pm
          H
          Pn
          Pd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x05#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 21 20)) == (0b10#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 15 9)) == (0b0100100#7 : (BitVec 7))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1)))))) : Bool) : Bool), 1408, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let Pm :=
          (BitVec.slice
            __opcode
            16
            4)
        let H :=
          (BitVec.slice
            __opcode
            10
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
        (decode_UZP1_P_PP__
          size
          Pm
          H
          Pn
          Pd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x05#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 21 20)) == (0b10#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 15 9)) == (0b0100110#7 : (BitVec 7))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1)))))) : Bool) : Bool), 1409, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let Pm :=
          (BitVec.slice
            __opcode
            16
            4)
        let H :=
          (BitVec.slice
            __opcode
            10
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
        (decode_UZP2_P_PP__
          size
          Pm
          H
          Pn
          Pd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x05#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 21 20)) == (0b10#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 15 9)) == (0b0100000#7 : (BitVec 7))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1)))))) : Bool) : Bool), 1410, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let Pm :=
          (BitVec.slice
            __opcode
            16
            4)
        let H :=
          (BitVec.slice
            __opcode
            10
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
        (decode_ZIP1_P_PP__
          size
          Pm
          H
          Pn
          Pd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x05#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 21 20)) == (0b10#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 15 9)) == (0b0100010#7 : (BitVec 7))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1)))))) : Bool) : Bool), 1411, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let Pm :=
          (BitVec.slice
            __opcode
            16
            4)
        let H :=
          (BitVec.slice
            __opcode
            10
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
        (decode_ZIP2_P_PP__
          size
          Pm
          H
          Pn
          Pd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x05#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0xE0E#12 : (BitVec 12)))) : Bool) : Bool), 1412, (do
        let size :=
          (BitVec.slice
            __opcode
            22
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
        (decode_REV_Z_Z__
          size
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x05#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001100#6 : (BitVec 6))))) : Bool) : Bool), 1413, (do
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
            0
            5)
        (decode_TBL_Z_ZZ_1
          size
          Zm
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x05#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001010#6 : (BitVec 6))))) : Bool) : Bool), 1414, (do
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
            0
            5)
        (decode_TBL_Z_ZZ_2
          size
          Zm
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x05#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b011100#6 : (BitVec 6))))) : Bool) : Bool), 1415, (do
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
        let H :=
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
        (decode_TRN1_Z_ZZ__
          size
          Zm
          H
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x05#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b011101#6 : (BitVec 6))))) : Bool) : Bool), 1416, (do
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
        let H :=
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
        (decode_TRN2_Z_ZZ__
          size
          Zm
          H
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x05#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b011010#6 : (BitVec 6))))) : Bool) : Bool), 1417, (do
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
        let H :=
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
        (decode_UZP1_Z_ZZ__
          size
          Zm
          H
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x05#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b011011#6 : (BitVec 6))))) : Bool) : Bool), 1418, (do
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
        let H :=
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
        (decode_UZP2_Z_ZZ__
          size
          Zm
          H
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x05#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b011000#6 : (BitVec 6))))) : Bool) : Bool), 1419, (do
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
        let H :=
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
        (decode_ZIP1_Z_ZZ__
          size
          Zm
          H
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x05#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b011001#6 : (BitVec 6))))) : Bool) : Bool), 1420, (do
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
        let H :=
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
        (decode_ZIP2_Z_ZZ__
          size
          Zm
          H
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b00000101101#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000110#6 : (BitVec 6)))) : Bool) : Bool), 1421, (do
        let Zm :=
          (BitVec.slice
            __opcode
            16
            5)
        let H :=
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
        (decode_TRN1_Z_ZZ_Q
          Zm
          H
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b00000101101#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000111#6 : (BitVec 6)))) : Bool) : Bool), 1422, (do
        let Zm :=
          (BitVec.slice
            __opcode
            16
            5)
        let H :=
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
        (decode_TRN2_Z_ZZ_Q
          Zm
          H
          Zn
          Zd)
        (pure false))⟩ ]

end
end IsaWitness.Std.Cycle.RegistryV2.Model
