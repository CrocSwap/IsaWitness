/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Site
public import ArmFull.Fn.M1082

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.exception

def sVESeg4Sites (real : Type) [SailReal real] (__opcode : BitVec 32) : List (Site Bool) := [
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000000#6 : (BitVec 6))))) : Bool) : Bool), 1224, (do
        let size := (BitVec.slice __opcode 22 2)
        let Zm := (BitVec.slice __opcode 16 5)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_ADD_Z_ZZ__ size Zm Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b00000100001#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001100#6 : (BitVec 6)))) : Bool) : Bool), 1225, (do
        let Zm := (BitVec.slice __opcode 16 5)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_AND_Z_ZZ__ Zm Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b00000100111#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001100#6 : (BitVec 6)))) : Bool) : Bool), 1226, (do
        let Zm := (BitVec.slice __opcode 16 5)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_BIC_Z_ZZ__ Zm Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b00000100101#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001100#6 : (BitVec 6)))) : Bool) : Bool), 1227, (do
        let Zm := (BitVec.slice __opcode 16 5)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_EOR_Z_ZZ__ Zm Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b00000100011#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001100#6 : (BitVec 6)))) : Bool) : Bool), 1228, (do
        let Zm := (BitVec.slice __opcode 16 5)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_ORR_Z_ZZ__ Zm Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000001#6 : (BitVec 6))))) : Bool) : Bool), 1229, (do
        let size := (BitVec.slice __opcode 22 2)
        let Zm := (BitVec.slice __opcode 16 5)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_SUB_Z_ZZ__ size Zm Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b000000000#9 : (BitVec 9)))) : Bool) : Bool), 1230, (do
        let size := (BitVec.slice __opcode 22 2)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zm := (BitVec.slice __opcode 5 5)
        let Zdn := (BitVec.slice __opcode 0 5)
        (decode_ADD_Z_P_ZZ__ size Pg Zm Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b011010000#9 : (BitVec 9)))) : Bool) : Bool), 1231, (do
        let size := (BitVec.slice __opcode 22 2)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zm := (BitVec.slice __opcode 5 5)
        let Zdn := (BitVec.slice __opcode 0 5)
        (decode_AND_Z_P_ZZ__ size Pg Zm Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b011011000#9 : (BitVec 9)))) : Bool) : Bool), 1232, (do
        let size := (BitVec.slice __opcode 22 2)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zm := (BitVec.slice __opcode 5 5)
        let Zdn := (BitVec.slice __opcode 0 5)
        (decode_BIC_Z_P_ZZ__ size Pg Zm Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b011001000#9 : (BitVec 9)))) : Bool) : Bool), 1233, (do
        let size := (BitVec.slice __opcode 22 2)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zm := (BitVec.slice __opcode 5 5)
        let Zdn := (BitVec.slice __opcode 0 5)
        (decode_EOR_Z_P_ZZ__ size Pg Zm Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b010011100#9 : (BitVec 9)))) : Bool) : Bool), 1234, (do
        let size := (BitVec.slice __opcode 22 2)
        let R := (BitVec.slice __opcode 18 1)
        let L := (BitVec.slice __opcode 17 1)
        let U := (BitVec.slice __opcode 16 1)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zm := (BitVec.slice __opcode 5 5)
        let Zdn := (BitVec.slice __opcode 0 5)
        (decode_LSL_Z_P_ZZ__ size R L U Pg Zm Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b010111100#9 : (BitVec 9)))) : Bool) : Bool), 1235, (do
        let size := (BitVec.slice __opcode 22 2)
        let R := (BitVec.slice __opcode 18 1)
        let L := (BitVec.slice __opcode 17 1)
        let U := (BitVec.slice __opcode 16 1)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zm := (BitVec.slice __opcode 5 5)
        let Zdn := (BitVec.slice __opcode 0 5)
        (decode_LSLR_Z_P_ZZ__ size R L U Pg Zm Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b010000000#9 : (BitVec 9)))) : Bool) : Bool), 1236, (do
        let size := (BitVec.slice __opcode 22 2)
        let H := (BitVec.slice __opcode 17 1)
        let U := (BitVec.slice __opcode 16 1)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zm := (BitVec.slice __opcode 5 5)
        let Zdn := (BitVec.slice __opcode 0 5)
        (decode_MUL_Z_P_ZZ__ size H U Pg Zm Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b011000000#9 : (BitVec 9)))) : Bool) : Bool), 1237, (do
        let size := (BitVec.slice __opcode 22 2)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zm := (BitVec.slice __opcode 5 5)
        let Zdn := (BitVec.slice __opcode 0 5)
        (decode_ORR_Z_P_ZZ__ size Pg Zm Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b000001000#9 : (BitVec 9)))) : Bool) : Bool), 1238, (do
        let size :=
          (BitVec.slice __opcode 22 2)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zm := (BitVec.slice __opcode 5 5)
        let Zdn := (BitVec.slice __opcode 0 5)
        (decode_SUB_Z_P_ZZ__ size Pg Zm Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b000011000#9 : (BitVec 9)))) : Bool) : Bool), 1239, (do
        let size :=
          (BitVec.slice __opcode 22 2)
        let Pg :=
          (BitVec.slice __opcode 10 3)
        let Zm :=
          (BitVec.slice __opcode 5 5)
        let Zdn :=
          (BitVec.slice __opcode 0 5)
        (decode_SUBR_Z_P_ZZ__ size Pg Zm
          Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b010001100#9 : (BitVec 9)))) : Bool) : Bool), 1240, (do
        let size :=
          (BitVec.slice __opcode 22 2)
        let R :=
          (BitVec.slice __opcode 18 1)
        let L :=
          (BitVec.slice __opcode 17 1)
        let U :=
          (BitVec.slice __opcode 16 1)
        let Pg :=
          (BitVec.slice __opcode 10 3)
        let Zm :=
          (BitVec.slice __opcode 5 5)
        let Zdn :=
          (BitVec.slice __opcode 0 5)
        (decode_LSR_Z_P_ZZ__ size R L
          U Pg Zm Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b010000100#9 : (BitVec 9)))) : Bool) : Bool), 1241, (do
        let size :=
          (BitVec.slice __opcode
            22 2)
        let R :=
          (BitVec.slice __opcode
            18 1)
        let L :=
          (BitVec.slice __opcode
            17 1)
        let U :=
          (BitVec.slice __opcode
            16 1)
        let Pg :=
          (BitVec.slice __opcode
            10 3)
        let Zm :=
          (BitVec.slice __opcode 5
            5)
        let Zdn :=
          (BitVec.slice __opcode 0
            5)
        (decode_ASR_Z_P_ZZ__ size
          R L U Pg Zm Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b010101100#9 : (BitVec 9)))) : Bool) : Bool), 1242, (do
        let size :=
          (BitVec.slice
            __opcode 22 2)
        let R :=
          (BitVec.slice
            __opcode 18 1)
        let L :=
          (BitVec.slice
            __opcode 17 1)
        let U :=
          (BitVec.slice
            __opcode 16 1)
        let Pg :=
          (BitVec.slice
            __opcode 10 3)
        let Zm :=
          (BitVec.slice
            __opcode 5 5)
        let Zdn :=
          (BitVec.slice
            __opcode 0 5)
        (decode_LSRR_Z_P_ZZ__
          size R L U Pg Zm Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b010100100#9 : (BitVec 9)))) : Bool) : Bool), 1243, (do
        let size :=
          (BitVec.slice
            __opcode 22 2)
        let R :=
          (BitVec.slice
            __opcode 18 1)
        let L :=
          (BitVec.slice
            __opcode 17 1)
        let U :=
          (BitVec.slice
            __opcode 16 1)
        let Pg :=
          (BitVec.slice
            __opcode 10 3)
        let Zm :=
          (BitVec.slice
            __opcode 5 5)
        let Zdn :=
          (BitVec.slice
            __opcode 0 5)
        (decode_ASRR_Z_P_ZZ__
          size R L U Pg Zm
          Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b001101000#9 : (BitVec 9)))) : Bool) : Bool), 1244, (do
        let size :=
          (BitVec.slice
            __opcode
            22 2)
        let U :=
          (BitVec.slice
            __opcode
            16 1)
        let Pg :=
          (BitVec.slice
            __opcode
            10 3)
        let Zm :=
          (BitVec.slice
            __opcode 5
            5)
        let Zdn :=
          (BitVec.slice
            __opcode 0
            5)
        (decode_UABD_Z_P_ZZ__
          size U Pg Zm
          Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b001100000#9 : (BitVec 9)))) : Bool) : Bool), 1245, (do
        let size :=
          (BitVec.slice
            __opcode
            22 2)
        let U :=
          (BitVec.slice
            __opcode
            16 1)
        let Pg :=
          (BitVec.slice
            __opcode
            10 3)
        let Zm :=
          (BitVec.slice
            __opcode
            5 5)
        let Zdn :=
          (BitVec.slice
            __opcode
            0 5)
        (decode_SABD_Z_P_ZZ__
          size U
          Pg Zm
          Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b010101000#9 : (BitVec 9)))) : Bool) : Bool), 1246, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let R :=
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
        (decode_UDIV_Z_P_ZZ__ (real := real)
          size
          R U
          Pg
          Zm
          Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b010100000#9 : (BitVec 9)))) : Bool) : Bool), 1247, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let R :=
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
        (decode_SDIV_Z_P_ZZ__ (real := real)
          size
          R
          U
          Pg
          Zm
          Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b010111000#9 : (BitVec 9)))) : Bool) : Bool), 1248, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let R :=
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
        (decode_UDIVR_Z_P_ZZ__ (real := real)
          size
          R
          U
          Pg
          Zm
          Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b010110000#9 : (BitVec 9)))) : Bool) : Bool), 1249, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let R :=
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
        (decode_SDIVR_Z_P_ZZ__ (real := real)
          size
          R
          U
          Pg
          Zm
          Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b001001000#9 : (BitVec 9)))) : Bool) : Bool), 1250, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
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
        (decode_UMAX_Z_P_ZZ__
          size
          U
          Pg
          Zm
          Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b001000000#9 : (BitVec 9)))) : Bool) : Bool), 1251, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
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
        (decode_SMAX_Z_P_ZZ__
          size
          U
          Pg
          Zm
          Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b001011000#9 : (BitVec 9)))) : Bool) : Bool), 1252, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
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
        (decode_UMIN_Z_P_ZZ__
          size
          U
          Pg
          Zm
          Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b001010000#9 : (BitVec 9)))) : Bool) : Bool), 1253, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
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
        (decode_SMIN_Z_P_ZZ__
          size
          U
          Pg
          Zm
          Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b010011000#9 : (BitVec 9)))) : Bool) : Bool), 1254, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let H :=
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
        (decode_UMULH_Z_P_ZZ__
          size
          H
          U
          Pg
          Zm
          Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b010010000#9 : (BitVec 9)))) : Bool) : Bool), 1255, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let H :=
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
        (decode_SMULH_Z_P_ZZ__
          size
          H
          U
          Pg
          Zm
          Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x25#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b000#3 : (BitVec 3))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b11#2 : (BitVec 2))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1))))))) : Bool) : Bool), 1256, (do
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
        let sf :=
          (BitVec.slice
            __opcode
            12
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
            4
            1)
        let Pd :=
          (BitVec.slice
            __opcode
            0
            4)
        (decode_WHILELO_P_P_RR__
          size
          Rm
          sf
          U
          lt
          Rn
          eq
          Pd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x25#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b000#3 : (BitVec 3))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b11#2 : (BitVec 2))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (1#1 : (BitVec 1))))))) : Bool) : Bool), 1257, (do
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
        let sf :=
          (BitVec.slice
            __opcode
            12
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
            4
            1)
        let Pd :=
          (BitVec.slice
            __opcode
            0
            4)
        (decode_WHILELS_P_P_RR__
          size
          Rm
          sf
          U
          lt
          Rn
          eq
          Pd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x25#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b000#3 : (BitVec 3))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b01#2 : (BitVec 2))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1))))))) : Bool) : Bool), 1258, (do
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
        let sf :=
          (BitVec.slice
            __opcode
            12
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
            4
            1)
        let Pd :=
          (BitVec.slice
            __opcode
            0
            4)
        (decode_WHILELT_P_P_RR__
          size
          Rm
          sf
          U
          lt
          Rn
          eq
          Pd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x25#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b000#3 : (BitVec 3))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b01#2 : (BitVec 2))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (1#1 : (BitVec 1))))))) : Bool) : Bool), 1259, (do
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
        let sf :=
          (BitVec.slice
            __opcode
            12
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
            4
            1)
        let Pd :=
          (BitVec.slice
            __opcode
            0
            4)
        (decode_WHILELE_P_P_RR__
          size
          Rm
          sf
          U
          lt
          Rn
          eq
          Pd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x25#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b000#3 : (BitVec 3))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b10#2 : (BitVec 2))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (1#1 : (BitVec 1))))))) : Bool) : Bool), 1260, (do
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
        let sf :=
          (BitVec.slice
            __opcode
            12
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
            4
            1)
        let Pd :=
          (BitVec.slice
            __opcode
            0
            4)
        (decode_WHILEHI_P_P_RR__
          size
          Rm
          sf
          U
          lt
          Rn
          eq
          Pd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x25#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b000#3 : (BitVec 3))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b10#2 : (BitVec 2))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1))))))) : Bool) : Bool), 1261, (do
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
        let sf :=
          (BitVec.slice
            __opcode
            12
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
            4
            1)
        let Pd :=
          (BitVec.slice
            __opcode
            0
            4)
        (decode_WHILEHS_P_P_RR__
          size
          Rm
          sf
          U
          lt
          Rn
          eq
          Pd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x25#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b000#3 : (BitVec 3))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b00#2 : (BitVec 2))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (1#1 : (BitVec 1))))))) : Bool) : Bool), 1262, (do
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
        let sf :=
          (BitVec.slice
            __opcode
            12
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
            4
            1)
        let Pd :=
          (BitVec.slice
            __opcode
            0
            4)
        (decode_WHILEGT_P_P_RR__
          size
          Rm
          sf
          U
          lt
          Rn
          eq
          Pd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x25#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b000#3 : (BitVec 3))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b00#2 : (BitVec 2))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1))))))) : Bool) : Bool), 1263, (do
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
        let sf :=
          (BitVec.slice
            __opcode
            12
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
            4
            1)
        let Pd :=
          (BitVec.slice
            __opcode
            0
            4)
        (decode_WHILEGE_P_P_RR__
          size
          Rm
          sf
          U
          lt
          Rn
          eq
          Pd)
        (pure false))⟩ ]

end
end IsaWitness.Std.Cycle.RegistryV2.Model
