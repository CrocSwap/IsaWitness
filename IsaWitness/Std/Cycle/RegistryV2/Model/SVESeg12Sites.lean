/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Site
public import ArmFull.Fn.M1087

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.exception

def sVESeg12Sites (__opcode : BitVec 32) : List (Site Bool) := [
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b010001010#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000110#6 : (BitVec 6))))) : Bool) : Bool), 1554, (do
        let tszh := (BitVec.slice __opcode 22 1)
        let tszl := (BitVec.slice __opcode 19 2)
        let imm3 := (BitVec.slice __opcode 16 3)
        let U := (BitVec.slice __opcode 12 1)
        let R := (BitVec.slice __opcode 11 1)
        let T := (BitVec.slice __opcode 10 1)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_RSHRNB_Z_ZI__ tszh tszl imm3 U R T Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b010001010#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000111#6 : (BitVec 6))))) : Bool) : Bool), 1555, (do
        let tszh := (BitVec.slice __opcode 22 1)
        let tszl := (BitVec.slice __opcode 19 2)
        let imm3 := (BitVec.slice __opcode 16 3)
        let U := (BitVec.slice __opcode 12 1)
        let R := (BitVec.slice __opcode 11 1)
        let T := (BitVec.slice __opcode 10 1)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_RSHRNT_Z_ZI__ tszh tszl imm3 U R T Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b010001010#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001000#6 : (BitVec 6))))) : Bool) : Bool), 1556, (do
        let tszh := (BitVec.slice __opcode 22 1)
        let tszl := (BitVec.slice __opcode 19 2)
        let imm3 := (BitVec.slice __opcode 16 3)
        let U := (BitVec.slice __opcode 12 1)
        let R := (BitVec.slice __opcode 11 1)
        let T := (BitVec.slice __opcode 10 1)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_SQSHRNB_Z_ZI__ tszh tszl imm3 U R T Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b010001010#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001001#6 : (BitVec 6))))) : Bool) : Bool), 1557, (do
        let tszh := (BitVec.slice __opcode 22 1)
        let tszl := (BitVec.slice __opcode 19 2)
        let imm3 := (BitVec.slice __opcode 16 3)
        let U := (BitVec.slice __opcode 12 1)
        let R := (BitVec.slice __opcode 11 1)
        let T := (BitVec.slice __opcode 10 1)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_SQSHRNT_Z_ZI__ tszh tszl imm3 U R T Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b010001010#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001100#6 : (BitVec 6))))) : Bool) : Bool), 1558, (do
        let tszh := (BitVec.slice __opcode 22 1)
        let tszl := (BitVec.slice __opcode 19 2)
        let imm3 := (BitVec.slice __opcode 16 3)
        let U := (BitVec.slice __opcode 12 1)
        let R := (BitVec.slice __opcode 11 1)
        let T := (BitVec.slice __opcode 10 1)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_UQSHRNB_Z_ZI__ tszh tszl imm3 U R T Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b010001010#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001101#6 : (BitVec 6))))) : Bool) : Bool), 1559, (do
        let tszh := (BitVec.slice __opcode 22 1)
        let tszl := (BitVec.slice __opcode 19 2)
        let imm3 := (BitVec.slice __opcode 16 3)
        let U := (BitVec.slice __opcode 12 1)
        let R := (BitVec.slice __opcode 11 1)
        let T := (BitVec.slice __opcode 10 1)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_UQSHRNT_Z_ZI__ tszh tszl imm3 U R T Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b010001010#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001010#6 : (BitVec 6))))) : Bool) : Bool), 1560, (do
        let tszh := (BitVec.slice __opcode 22 1)
        let tszl := (BitVec.slice __opcode 19 2)
        let imm3 := (BitVec.slice __opcode 16 3)
        let U := (BitVec.slice __opcode 12 1)
        let R := (BitVec.slice __opcode 11 1)
        let T := (BitVec.slice __opcode 10 1)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_SQRSHRNB_Z_ZI__ tszh tszl imm3 U R T Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b010001010#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001011#6 : (BitVec 6))))) : Bool) : Bool), 1561, (do
        let tszh := (BitVec.slice __opcode 22 1)
        let tszl := (BitVec.slice __opcode 19 2)
        let imm3 := (BitVec.slice __opcode 16 3)
        let U := (BitVec.slice __opcode 12 1)
        let R := (BitVec.slice __opcode 11 1)
        let T := (BitVec.slice __opcode 10 1)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_SQRSHRNT_Z_ZI__ tszh tszl imm3 U R T Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b010001010#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001110#6 : (BitVec 6))))) : Bool) : Bool), 1562, (do
        let tszh := (BitVec.slice __opcode 22 1)
        let tszl := (BitVec.slice __opcode 19 2)
        let imm3 := (BitVec.slice __opcode 16 3)
        let U := (BitVec.slice __opcode 12 1)
        let R := (BitVec.slice __opcode 11 1)
        let T := (BitVec.slice __opcode 10 1)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_UQRSHRNB_Z_ZI__ tszh tszl imm3 U R T Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b010001010#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001111#6 : (BitVec 6))))) : Bool) : Bool), 1563, (do
        let tszh := (BitVec.slice __opcode 22 1)
        let tszl := (BitVec.slice __opcode 19 2)
        let imm3 := (BitVec.slice __opcode 16 3)
        let U := (BitVec.slice __opcode 12 1)
        let R := (BitVec.slice __opcode 11 1)
        let T := (BitVec.slice __opcode 10 1)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_UQRSHRNT_Z_ZI__ tszh tszl imm3 U R T Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b010001010#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000000#6 : (BitVec 6))))) : Bool) : Bool), 1564, (do
        let tszh := (BitVec.slice __opcode 22 1)
        let tszl := (BitVec.slice __opcode 19 2)
        let imm3 := (BitVec.slice __opcode 16 3)
        let U := (BitVec.slice __opcode 12 1)
        let R := (BitVec.slice __opcode 11 1)
        let T := (BitVec.slice __opcode 10 1)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_SQSHRUNB_Z_ZI__ tszh tszl imm3 U R T Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b010001010#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000001#6 : (BitVec 6))))) : Bool) : Bool), 1565, (do
        let tszh := (BitVec.slice __opcode 22 1)
        let tszl := (BitVec.slice __opcode 19 2)
        let imm3 := (BitVec.slice __opcode 16 3)
        let U := (BitVec.slice __opcode 12 1)
        let R := (BitVec.slice __opcode 11 1)
        let T := (BitVec.slice __opcode 10 1)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_SQSHRUNT_Z_ZI__ tszh tszl imm3 U R T Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b010001010#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000010#6 : (BitVec 6))))) : Bool) : Bool), 1566, (do
        let tszh := (BitVec.slice __opcode 22 1)
        let tszl := (BitVec.slice __opcode 19 2)
        let imm3 := (BitVec.slice __opcode 16 3)
        let U := (BitVec.slice __opcode 12 1)
        let R := (BitVec.slice __opcode 11 1)
        let T := (BitVec.slice __opcode 10 1)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_SQRSHRUNB_Z_ZI__ tszh tszl imm3 U R T
          Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b010001010#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000011#6 : (BitVec 6))))) : Bool) : Bool), 1567, (do
        let tszh := (BitVec.slice __opcode 22 1)
        let tszl := (BitVec.slice __opcode 19 2)
        let imm3 := (BitVec.slice __opcode 16 3)
        let U := (BitVec.slice __opcode 12 1)
        let R := (BitVec.slice __opcode 11 1)
        let T := (BitVec.slice __opcode 10 1)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_SQRSHRUNT_Z_ZI__ tszh tszl imm3 U
          R T Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b001100100#9 : (BitVec 9)))) : Bool) : Bool), 1568, (do
        let tszh :=
          (BitVec.slice __opcode 22 2)
        let L := (BitVec.slice __opcode 17 1)
        let U := (BitVec.slice __opcode 16 1)
        let Pg := (BitVec.slice __opcode 10 3)
        let tszl :=
          (BitVec.slice __opcode 8 2)
        let imm3 :=
          (BitVec.slice __opcode 5 3)
        let Zdn := (BitVec.slice __opcode 0 5)
        (decode_SRSHR_Z_P_ZI__ tszh L U Pg
          tszl imm3 Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b001101100#9 : (BitVec 9)))) : Bool) : Bool), 1569, (do
        let tszh :=
          (BitVec.slice __opcode 22 2)
        let L :=
          (BitVec.slice __opcode 17 1)
        let U :=
          (BitVec.slice __opcode 16 1)
        let Pg :=
          (BitVec.slice __opcode 10 3)
        let tszl :=
          (BitVec.slice __opcode 8 2)
        let imm3 :=
          (BitVec.slice __opcode 5 3)
        let Zdn :=
          (BitVec.slice __opcode 0 5)
        (decode_URSHR_Z_P_ZI__ tszh L U Pg
          tszl imm3 Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b000110100#9 : (BitVec 9)))) : Bool) : Bool), 1570, (do
        let tszh :=
          (BitVec.slice __opcode 22 2)
        let L :=
          (BitVec.slice __opcode 17 1)
        let U :=
          (BitVec.slice __opcode 16 1)
        let Pg :=
          (BitVec.slice __opcode 10 3)
        let tszl :=
          (BitVec.slice __opcode 8 2)
        let imm3 :=
          (BitVec.slice __opcode 5 3)
        let Zdn :=
          (BitVec.slice __opcode 0 5)
        (decode_SQSHL_Z_P_ZI__ tszh L
          U Pg tszl imm3 Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b000111100#9 : (BitVec 9)))) : Bool) : Bool), 1571, (do
        let tszh :=
          (BitVec.slice __opcode
            22 2)
        let L :=
          (BitVec.slice __opcode
            17 1)
        let U :=
          (BitVec.slice __opcode
            16 1)
        let Pg :=
          (BitVec.slice __opcode
            10 3)
        let tszl :=
          (BitVec.slice __opcode 8
            2)
        let imm3 :=
          (BitVec.slice __opcode 5
            3)
        let Zdn :=
          (BitVec.slice __opcode 0
            5)
        (decode_UQSHL_Z_P_ZI__
          tszh L U Pg tszl imm3
          Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b001111100#9 : (BitVec 9)))) : Bool) : Bool), 1572, (do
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
        (decode_SQSHLU_Z_P_ZI__
          tszh L U Pg tszl
          imm3 Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b010001010#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b101000#6 : (BitVec 6))))) : Bool) : Bool), 1573, (do
        let tszh :=
          (BitVec.slice
            __opcode 22 1)
        let tszl :=
          (BitVec.slice
            __opcode 19 2)
        let imm3 :=
          (BitVec.slice
            __opcode 16 3)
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
        (decode_SSHLLB_Z_ZI__
          tszh tszl imm3 U
          T Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b010001010#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b101001#6 : (BitVec 6))))) : Bool) : Bool), 1574, (do
        let tszh :=
          (BitVec.slice
            __opcode
            22 1)
        let tszl :=
          (BitVec.slice
            __opcode
            19 2)
        let imm3 :=
          (BitVec.slice
            __opcode
            16 3)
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
        (decode_SSHLLT_Z_ZI__
          tszh tszl
          imm3 U T Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b010001010#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b101010#6 : (BitVec 6))))) : Bool) : Bool), 1575, (do
        let tszh :=
          (BitVec.slice
            __opcode
            22 1)
        let tszl :=
          (BitVec.slice
            __opcode
            19 2)
        let imm3 :=
          (BitVec.slice
            __opcode
            16 3)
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
        (decode_USHLLB_Z_ZI__
          tszh
          tszl
          imm3 U T
          Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b010001010#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b101011#6 : (BitVec 6))))) : Bool) : Bool), 1576, (do
        let tszh :=
          (BitVec.slice
            __opcode
            22
            1)
        let tszl :=
          (BitVec.slice
            __opcode
            19
            2)
        let imm3 :=
          (BitVec.slice
            __opcode
            16
            3)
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
        (decode_USHLLT_Z_ZI__
          tszh
          tszl
          imm3
          U T
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b010001010#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 18 10)) == (0b000010000#9 : (BitVec 9))))) : Bool) : Bool), 1577, (do
        let tszh :=
          (BitVec.slice
            __opcode
            22
            1)
        let tszl :=
          (BitVec.slice
            __opcode
            19
            2)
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
        (decode_SQXTNB_Z_ZZ__
          tszh
          tszl
          U
          T
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b010001010#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 18 10)) == (0b000010010#9 : (BitVec 9))))) : Bool) : Bool), 1578, (do
        let tszh :=
          (BitVec.slice
            __opcode
            22
            1)
        let tszl :=
          (BitVec.slice
            __opcode
            19
            2)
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
        (decode_UQXTNB_Z_ZZ__
          tszh
          tszl
          U
          T
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b010001010#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 18 10)) == (0b000010100#9 : (BitVec 9))))) : Bool) : Bool), 1579, (do
        let tszh :=
          (BitVec.slice
            __opcode
            22
            1)
        let tszl :=
          (BitVec.slice
            __opcode
            19
            2)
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
        (decode_SQXTUNB_Z_ZZ__
          tszh
          tszl
          T
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b010001010#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 18 10)) == (0b000010001#9 : (BitVec 9))))) : Bool) : Bool), 1580, (do
        let tszh :=
          (BitVec.slice
            __opcode
            22
            1)
        let tszl :=
          (BitVec.slice
            __opcode
            19
            2)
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
        (decode_SQXTNT_Z_ZZ__
          tszh
          tszl
          U
          T
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b010001010#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 18 10)) == (0b000010011#9 : (BitVec 9))))) : Bool) : Bool), 1581, (do
        let tszh :=
          (BitVec.slice
            __opcode
            22
            1)
        let tszl :=
          (BitVec.slice
            __opcode
            19
            2)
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
        (decode_UQXTNT_Z_ZZ__
          tszh
          tszl
          U
          T
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b010001010#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 18 10)) == (0b000010101#9 : (BitVec 9))))) : Bool) : Bool), 1582, (do
        let tszh :=
          (BitVec.slice
            __opcode
            22
            1)
        let tszl :=
          (BitVec.slice
            __opcode
            19
            2)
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
        (decode_SQXTUNT_Z_ZZ__
          tszh
          tszl
          T
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x45#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b011101#6 : (BitVec 6))))) : Bool) : Bool), 1583, (do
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
        (decode_SMULLT_Z_ZZ__
          size
          Zm
          U
          T
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x45#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b011100#6 : (BitVec 6))))) : Bool) : Bool), 1584, (do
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
        (decode_SMULLB_Z_ZZ__
          size
          Zm
          U
          T
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x45#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b011111#6 : (BitVec 6))))) : Bool) : Bool), 1585, (do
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
        (decode_UMULLT_Z_ZZ__
          size
          Zm
          U
          T
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x45#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b011110#6 : (BitVec 6))))) : Bool) : Bool), 1586, (do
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
        (decode_UMULLB_Z_ZZ__
          size
          Zm
          U
          T
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x45#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b011001#6 : (BitVec 6))))) : Bool) : Bool), 1587, (do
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
        (decode_SQDMULLT_Z_ZZ__
          size
          Zm
          U
          T
          Zn
          Zd)
        (pure false))⟩ ]

end
end IsaWitness.Std.Cycle.RegistryV2.Model
