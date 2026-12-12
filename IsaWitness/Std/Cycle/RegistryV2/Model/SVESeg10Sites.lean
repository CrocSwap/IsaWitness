/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Site
public import ArmFull.Fn.M1233

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.exception

def sVESeg10Sites (real : Type) [SailReal real] (__opcode : BitVec 32) : List (Site Bool) := [
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0x254#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 15 14)) == (0b01#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 9 9)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (1#1 : (BitVec 1)))))) : Bool) : Bool), 1471, (do
        let S := (BitVec.slice __opcode 22 1)
        let Pm := (BitVec.slice __opcode 16 4)
        let Pg := (BitVec.slice __opcode 10 4)
        let Pn := (BitVec.slice __opcode 5 4)
        let Pd := (BitVec.slice __opcode 0 4)
        (decode_BICS_P_P_PP_Z S Pm Pg Pn Pd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0x250#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 15 14)) == (0b01#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 9 9)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1)))))) : Bool) : Bool), 1472, (do
        let S := (BitVec.slice __opcode 22 1)
        let Pm := (BitVec.slice __opcode 16 4)
        let Pg := (BitVec.slice __opcode 10 4)
        let Pn := (BitVec.slice __opcode 5 4)
        let Pd := (BitVec.slice __opcode 0 4)
        (decode_EOR_P_P_PP_Z S Pm Pg Pn Pd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0x254#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 15 14)) == (0b01#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 9 9)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1)))))) : Bool) : Bool), 1473, (do
        let S := (BitVec.slice __opcode 22 1)
        let Pm := (BitVec.slice __opcode 16 4)
        let Pg := (BitVec.slice __opcode 10 4)
        let Pn := (BitVec.slice __opcode 5 4)
        let Pd := (BitVec.slice __opcode 0 4)
        (decode_EORS_P_P_PP_Z S Pm Pg Pn Pd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0x258#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 15 14)) == (0b01#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 9 9)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (1#1 : (BitVec 1)))))) : Bool) : Bool), 1474, (do
        let S := (BitVec.slice __opcode 22 1)
        let Pm := (BitVec.slice __opcode 16 4)
        let Pg := (BitVec.slice __opcode 10 4)
        let Pn := (BitVec.slice __opcode 5 4)
        let Pd := (BitVec.slice __opcode 0 4)
        (decode_NAND_P_P_PP_Z S Pm Pg Pn Pd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0x25C#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 15 14)) == (0b01#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 9 9)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (1#1 : (BitVec 1)))))) : Bool) : Bool), 1475, (do
        let S := (BitVec.slice __opcode 22 1)
        let Pm := (BitVec.slice __opcode 16 4)
        let Pg := (BitVec.slice __opcode 10 4)
        let Pn := (BitVec.slice __opcode 5 4)
        let Pd := (BitVec.slice __opcode 0 4)
        (decode_NANDS_P_P_PP_Z S Pm Pg Pn Pd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0x258#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 15 14)) == (0b01#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 9 9)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1)))))) : Bool) : Bool), 1476, (do
        let S := (BitVec.slice __opcode 22 1)
        let Pm := (BitVec.slice __opcode 16 4)
        let Pg := (BitVec.slice __opcode 10 4)
        let Pn := (BitVec.slice __opcode 5 4)
        let Pd := (BitVec.slice __opcode 0 4)
        (decode_NOR_P_P_PP_Z S Pm Pg Pn Pd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0x25C#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 15 14)) == (0b01#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 9 9)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1)))))) : Bool) : Bool), 1477, (do
        let S := (BitVec.slice __opcode 22 1)
        let Pm := (BitVec.slice __opcode 16 4)
        let Pg := (BitVec.slice __opcode 10 4)
        let Pn := (BitVec.slice __opcode 5 4)
        let Pd := (BitVec.slice __opcode 0 4)
        (decode_NORS_P_P_PP_Z S Pm Pg Pn Pd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0x258#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 15 14)) == (0b01#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 9 9)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (1#1 : (BitVec 1)))))) : Bool) : Bool), 1478, (do
        let S := (BitVec.slice __opcode 22 1)
        let Pm := (BitVec.slice __opcode 16 4)
        let Pg := (BitVec.slice __opcode 10 4)
        let Pn := (BitVec.slice __opcode 5 4)
        let Pd := (BitVec.slice __opcode 0 4)
        (decode_ORN_P_P_PP_Z S Pm Pg Pn Pd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0x25C#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 15 14)) == (0b01#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 9 9)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (1#1 : (BitVec 1)))))) : Bool) : Bool), 1479, (do
        let S := (BitVec.slice __opcode 22 1)
        let Pm := (BitVec.slice __opcode 16 4)
        let Pg := (BitVec.slice __opcode 10 4)
        let Pn := (BitVec.slice __opcode 5 4)
        let Pd := (BitVec.slice __opcode 0 4)
        (decode_ORNS_P_P_PP_Z S Pm Pg Pn Pd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0x258#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 15 14)) == (0b01#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 9 9)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1)))))) : Bool) : Bool), 1480, (do
        let S := (BitVec.slice __opcode 22 1)
        let Pm := (BitVec.slice __opcode 16 4)
        let Pg := (BitVec.slice __opcode 10 4)
        let Pn := (BitVec.slice __opcode 5 4)
        let Pd := (BitVec.slice __opcode 0 4)
        (decode_ORR_P_P_PP_Z S Pm Pg Pn Pd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0x25C#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 15 14)) == (0b01#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 9 9)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1)))))) : Bool) : Bool), 1481, (do
        let S := (BitVec.slice __opcode 22 1)
        let Pm := (BitVec.slice __opcode 16 4)
        let Pg := (BitVec.slice __opcode 10 4)
        let Pn := (BitVec.slice __opcode 5 4)
        let Pd := (BitVec.slice __opcode 0 4)
        (decode_ORRS_P_P_PP_Z S Pm Pg Pn Pd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0x250#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 15 14)) == (0b01#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 9 9)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (1#1 : (BitVec 1)))))) : Bool) : Bool), 1482, (do
        let S := (BitVec.slice __opcode 22 1)
        let Pm := (BitVec.slice __opcode 16 4)
        let Pg := (BitVec.slice __opcode 10 4)
        let Pn := (BitVec.slice __opcode 5 4)
        let Pd := (BitVec.slice __opcode 0 4)
        (decode_SEL_P_P_PP__ S Pm Pg Pn Pd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 23) (Sail.BitVec.extractLsb __opcode 31 9)) == (0b00100101010110001100000#23 : (BitVec 23))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1)))) : Bool) : Bool), 1483, (do
        let S := (BitVec.slice __opcode 22 1)
        let Pg := (BitVec.slice __opcode 5 4)
        let Pdn := (BitVec.slice __opcode 0 4)
        (decode_PFIRST_P_P_P__ S Pg Pdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x25#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 13) (Sail.BitVec.extractLsb __opcode 21 9)) == (0b0110011100010#13 : (BitVec 13))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 1484, (do
        let size := (BitVec.slice __opcode 22 2)
        let Pv := (BitVec.slice __opcode 5 4)
        let Pdn := (BitVec.slice __opcode 0 4)
        (decode_PNEXT_P_P_P__ size Pv Pdn)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 21) (Sail.BitVec.extractLsb __opcode 31 11)) == (0b000001001011111101010#21 : (BitVec 21))) : Bool) : Bool), 1485, (do
        let imm6 :=
          (BitVec.slice __opcode 5 6)
        let Rd := (BitVec.slice __opcode 0 5)
        (decode_RDVL_R_I__ imm6 Rd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x05#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 15 14)) == (0b11#2 : (BitVec 2))))) : Bool) : Bool), 1486, (do
        let size :=
          (BitVec.slice __opcode 22 2)
        let Zm :=
          (BitVec.slice __opcode 16 5)
        let Pv :=
          (BitVec.slice __opcode 10 4)
        let Zn :=
          (BitVec.slice __opcode 5 5)
        let Zd :=
          (BitVec.slice __opcode 0 5)
        (decode_SEL_Z_P_ZZ__ size Zm Pv Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b100111#6 : (BitVec 6))))) : Bool) : Bool), 1487, (do
        let tszh :=
          (BitVec.slice __opcode 22 2)
        let tszl :=
          (BitVec.slice __opcode 19 2)
        let imm3 :=
          (BitVec.slice __opcode 16 3)
        let Zn :=
          (BitVec.slice __opcode 5 5)
        let Zd :=
          (BitVec.slice __opcode 0 5)
        (decode_LSL_Z_ZI__ tszh tszl
          imm3 Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b100101#6 : (BitVec 6))))) : Bool) : Bool), 1488, (do
        let tszh :=
          (BitVec.slice __opcode
            22 2)
        let tszl :=
          (BitVec.slice __opcode
            19 2)
        let imm3 :=
          (BitVec.slice __opcode
            16 3)
        let U :=
          (BitVec.slice __opcode
            10 1)
        let Zn :=
          (BitVec.slice __opcode 5
            5)
        let Zd :=
          (BitVec.slice __opcode 0
            5)
        (decode_LSR_Z_ZI__ tszh
          tszl imm3 U Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b100100#6 : (BitVec 6))))) : Bool) : Bool), 1489, (do
        let tszh :=
          (BitVec.slice
            __opcode 22 2)
        let tszl :=
          (BitVec.slice
            __opcode 19 2)
        let imm3 :=
          (BitVec.slice
            __opcode 16 3)
        let U :=
          (BitVec.slice
            __opcode 10 1)
        let Zn :=
          (BitVec.slice
            __opcode 5 5)
        let Zd :=
          (BitVec.slice
            __opcode 0 5)
        (decode_ASR_Z_ZI__
          tszh tszl imm3 U Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b000100100#9 : (BitVec 9)))) : Bool) : Bool), 1490, (do
        let tszh :=
          (BitVec.slice
            __opcode 22 2)
        let L :=
          (BitVec.slice
            __opcode 17 1)
        let U :=
          (BitVec.slice
            __opcode 16 1)
        let Pg :=
          (BitVec.slice
            __opcode 10 3)
        let tszl :=
          (BitVec.slice
            __opcode 8 2)
        let imm3 :=
          (BitVec.slice
            __opcode 5 3)
        let Zdn :=
          (BitVec.slice
            __opcode 0 5)
        (decode_ASRD_Z_P_ZI__
          tszh L U Pg tszl
          imm3 Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b000011100#9 : (BitVec 9)))) : Bool) : Bool), 1491, (do
        let tszh :=
          (BitVec.slice
            __opcode
            22 2)
        let L :=
          (BitVec.slice
            __opcode
            17 1)
        let U :=
          (BitVec.slice
            __opcode
            16 1)
        let Pg :=
          (BitVec.slice
            __opcode
            10 3)
        let tszl :=
          (BitVec.slice
            __opcode 8
            2)
        let imm3 :=
          (BitVec.slice
            __opcode 5
            3)
        let Zdn :=
          (BitVec.slice
            __opcode 0
            5)
        (decode_LSL_Z_P_ZI__
          tszh L U Pg
          tszl imm3
          Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b000001100#9 : (BitVec 9)))) : Bool) : Bool), 1492, (do
        let tszh :=
          (BitVec.slice
            __opcode
            22 2)
        let L :=
          (BitVec.slice
            __opcode
            17 1)
        let U :=
          (BitVec.slice
            __opcode
            16 1)
        let Pg :=
          (BitVec.slice
            __opcode
            10 3)
        let tszl :=
          (BitVec.slice
            __opcode
            8 2)
        let imm3 :=
          (BitVec.slice
            __opcode
            5 3)
        let Zdn :=
          (BitVec.slice
            __opcode
            0 5)
        (decode_LSR_Z_P_ZI__
          tszh L U
          Pg tszl
          imm3 Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b000000100#9 : (BitVec 9)))) : Bool) : Bool), 1493, (do
        let tszh :=
          (BitVec.slice
            __opcode
            22
            2)
        let L :=
          (BitVec.slice
            __opcode
            17
            1)
        let U :=
          (BitVec.slice
            __opcode
            16
            1)
        let Pg :=
          (BitVec.slice
            __opcode
            10
            3)
        let tszl :=
          (BitVec.slice
            __opcode
            8
            2)
        let imm3 :=
          (BitVec.slice
            __opcode
            5
            3)
        let Zdn :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_ASR_Z_P_ZI__
          tszh
          L U
          Pg
          tszl
          imm3
          Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b100011#6 : (BitVec 6))))) : Bool) : Bool), 1494, (do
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
        (decode_LSL_Z_ZW__
          size
          Zm
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b100001#6 : (BitVec 6))))) : Bool) : Bool), 1495, (do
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
        let U :=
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
        (decode_LSR_Z_ZW__
          size
          Zm
          U
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b100000#6 : (BitVec 6))))) : Bool) : Bool), 1496, (do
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
        let U :=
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
        (decode_ASR_Z_ZW__
          size
          Zm
          U
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b011011100#9 : (BitVec 9)))) : Bool) : Bool), 1497, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let R :=
          (BitVec.slice
            __opcode
            18
            1)
        let L :=
          (BitVec.slice
            __opcode
            17
            1)
        let U :=
          (BitVec.slice
            __opcode
            16
            1)
        let Pg :=
          (BitVec.slice
            __opcode
            10
            3)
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
        (decode_LSL_Z_P_ZW__
          size
          R
          L
          U
          Pg
          Zm
          Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b011001100#9 : (BitVec 9)))) : Bool) : Bool), 1498, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let R :=
          (BitVec.slice
            __opcode
            18
            1)
        let L :=
          (BitVec.slice
            __opcode
            17
            1)
        let U :=
          (BitVec.slice
            __opcode
            16
            1)
        let Pg :=
          (BitVec.slice
            __opcode
            10
            3)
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
        (decode_LSR_Z_P_ZW__
          size
          R
          L
          U
          Pg
          Zm
          Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b011000100#9 : (BitVec 9)))) : Bool) : Bool), 1499, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let R :=
          (BitVec.slice
            __opcode
            18
            1)
        let L :=
          (BitVec.slice
            __opcode
            17
            1)
        let U :=
          (BitVec.slice
            __opcode
            16
            1)
        let Pg :=
          (BitVec.slice
            __opcode
            10
            3)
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
        (decode_ASR_Z_P_ZW__
          size
          R
          L
          U
          Pg
          Zm
          Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b010110101#9 : (BitVec 9)))) : Bool) : Bool), 1500, (do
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
        (decode_ABS_Z_P_Z__
          size
          Pg
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b011000101#9 : (BitVec 9)))) : Bool) : Bool), 1501, (do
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
        (decode_CLS_Z_P_Z__
          size
          Pg
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b011001101#9 : (BitVec 9)))) : Bool) : Bool), 1502, (do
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
        (decode_CLZ_Z_P_Z__
          size
          Pg
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b011011101#9 : (BitVec 9)))) : Bool) : Bool), 1503, (do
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
        (decode_CNOT_Z_P_Z__
          size
          Pg
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b011010101#9 : (BitVec 9)))) : Bool) : Bool), 1504, (do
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
        (decode_CNT_Z_P_Z__
          size
          Pg
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b011100101#9 : (BitVec 9)))) : Bool) : Bool), 1505, (do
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
        (decode_FABS_Z_P_Z__ (real := real)
          size
          Pg
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b011101101#9 : (BitVec 9)))) : Bool) : Bool), 1506, (do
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
        (decode_FNEG_Z_P_Z__ (real := real)
          size
          Pg
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b010111101#9 : (BitVec 9)))) : Bool) : Bool), 1507, (do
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
        (decode_NEG_Z_P_Z__
          size
          Pg
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b011110101#9 : (BitVec 9)))) : Bool) : Bool), 1508, (do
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
        (decode_NOT_Z_P_Z__
          size
          Pg
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x05#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b100111100#9 : (BitVec 9)))) : Bool) : Bool), 1509, (do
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
        (decode_RBIT_Z_P_Z__
          size
          Pg
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000101#6 : (BitVec 6))))) : Bool) : Bool), 1510, (do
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
        let U :=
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
        (decode_UQADD_Z_ZZ__
          size
          Zm
          U
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000100#6 : (BitVec 6))))) : Bool) : Bool), 1511, (do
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
        let U :=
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
        (decode_SQADD_Z_ZZ__
          size
          Zm
          U
          Zn
          Zd)
        (pure false))⟩ ]

end
end IsaWitness.Std.Cycle.RegistryV2.Model
