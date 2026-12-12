/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Site
public import ArmFull.Fn.M1089

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.exception

def sVESeg15Sites (__opcode : BitVec 32) : List (Site Bool) := [
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01000100111#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0x6#4 : (BitVec 4)))) : Bool) : Bool), 1659, (do
        let size := (BitVec.slice __opcode 22 2)
        let i1 := (BitVec.slice __opcode 20 1)
        let Zm := (BitVec.slice __opcode 16 4)
        let rot := (BitVec.slice __opcode 10 2)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zda := (BitVec.slice __opcode 0 5)
        (decode_CMLA_Z_ZZZi_S size i1 Zm rot Zn Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x44#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0x3#4 : (BitVec 4))))) : Bool) : Bool), 1660, (do
        let size := (BitVec.slice __opcode 22 2)
        let Zm := (BitVec.slice __opcode 16 5)
        let rot := (BitVec.slice __opcode 10 2)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zda := (BitVec.slice __opcode 0 5)
        (decode_SQRDCMLAH_Z_ZZZ__ size Zm rot Zn Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01000100101#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0x7#4 : (BitVec 4)))) : Bool) : Bool), 1661, (do
        let size := (BitVec.slice __opcode 22 2)
        let i2 := (BitVec.slice __opcode 19 2)
        let Zm := (BitVec.slice __opcode 16 3)
        let rot := (BitVec.slice __opcode 10 2)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zda := (BitVec.slice __opcode 0 5)
        (decode_SQRDCMLAH_Z_ZZZi_H size i2 Zm rot Zn Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01000100111#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0x7#4 : (BitVec 4)))) : Bool) : Bool), 1662, (do
        let size := (BitVec.slice __opcode 22 2)
        let i1 := (BitVec.slice __opcode 20 1)
        let Zm := (BitVec.slice __opcode 16 4)
        let rot := (BitVec.slice __opcode 10 2)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zda := (BitVec.slice __opcode 0 5)
        (decode_SQRDCMLAH_Z_ZZZi_S size i1 Zm rot Zn Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b011000#6 : (BitVec 6))))) : Bool) : Bool), 1663, (do
        let size := (BitVec.slice __opcode 22 2)
        let Zm := (BitVec.slice __opcode 16 5)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_MUL_Z_ZZ__ size Zm Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b010001000#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111110#6 : (BitVec 6))))) : Bool) : Bool), 1664, (do
        let i3h := (BitVec.slice __opcode 22 1)
        let i3l := (BitVec.slice __opcode 19 2)
        let Zm := (BitVec.slice __opcode 16 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_MUL_Z_ZZi_H i3h i3l Zm Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01000100101#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111110#6 : (BitVec 6)))) : Bool) : Bool), 1665, (do
        let size := (BitVec.slice __opcode 22 2)
        let i2 := (BitVec.slice __opcode 19 2)
        let Zm := (BitVec.slice __opcode 16 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_MUL_Z_ZZi_S size i2 Zm Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01000100111#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111110#6 : (BitVec 6)))) : Bool) : Bool), 1666, (do
        let size := (BitVec.slice __opcode 22 2)
        let i1 := (BitVec.slice __opcode 20 1)
        let Zm := (BitVec.slice __opcode 16 4)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_MUL_Z_ZZi_D size i1 Zm Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b010001000#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000010#6 : (BitVec 6))))) : Bool) : Bool), 1667, (do
        let i3h := (BitVec.slice __opcode 22 1)
        let i3l := (BitVec.slice __opcode 19 2)
        let Zm := (BitVec.slice __opcode 16 3)
        let S := (BitVec.slice __opcode 10 1)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zda := (BitVec.slice __opcode 0 5)
        (decode_MLA_Z_ZZZi_H i3h i3l Zm S Zn Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01000100101#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000010#6 : (BitVec 6)))) : Bool) : Bool), 1668, (do
        let size := (BitVec.slice __opcode 22 2)
        let i2 := (BitVec.slice __opcode 19 2)
        let Zm := (BitVec.slice __opcode 16 3)
        let S := (BitVec.slice __opcode 10 1)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zda := (BitVec.slice __opcode 0 5)
        (decode_MLA_Z_ZZZi_S size i2 Zm S Zn Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01000100111#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000010#6 : (BitVec 6)))) : Bool) : Bool), 1669, (do
        let size := (BitVec.slice __opcode 22 2)
        let i1 := (BitVec.slice __opcode 20 1)
        let Zm := (BitVec.slice __opcode 16 4)
        let S := (BitVec.slice __opcode 10 1)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zda := (BitVec.slice __opcode 0 5)
        (decode_MLA_Z_ZZZi_D size i1 Zm S Zn Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b010001000#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000011#6 : (BitVec 6))))) : Bool) : Bool), 1670, (do
        let i3h := (BitVec.slice __opcode 22 1)
        let i3l := (BitVec.slice __opcode 19 2)
        let Zm := (BitVec.slice __opcode 16 3)
        let S := (BitVec.slice __opcode 10 1)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zda := (BitVec.slice __opcode 0 5)
        (decode_MLS_Z_ZZZi_H i3h i3l Zm S Zn Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01000100101#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000011#6 : (BitVec 6)))) : Bool) : Bool), 1671, (do
        let size := (BitVec.slice __opcode 22 2)
        let i2 := (BitVec.slice __opcode 19 2)
        let Zm := (BitVec.slice __opcode 16 3)
        let S := (BitVec.slice __opcode 10 1)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zda := (BitVec.slice __opcode 0 5)
        (decode_MLS_Z_ZZZi_S size i2 Zm S Zn Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01000100111#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000011#6 : (BitVec 6)))) : Bool) : Bool), 1672, (do
        let size := (BitVec.slice __opcode 22 2)
        let i1 := (BitVec.slice __opcode 20 1)
        let Zm := (BitVec.slice __opcode 16 4)
        let S := (BitVec.slice __opcode 10 1)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zda := (BitVec.slice __opcode 0 5)
        (decode_MLS_Z_ZZZi_D size i1 Zm S Zn Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01000100101#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0xC#4 : (BitVec 4))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 10 10)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 1673, (do
        let size :=
          (BitVec.slice __opcode 22 2)
        let i3h :=
          (BitVec.slice __opcode 19 2)
        let Zm := (BitVec.slice __opcode 16 3)
        let U := (BitVec.slice __opcode 12 1)
        let i3l :=
          (BitVec.slice __opcode 11 1)
        let T := (BitVec.slice __opcode 10 1)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_SMULLB_Z_ZZi_S size i3h Zm U
          i3l T Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01000100111#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0xC#4 : (BitVec 4))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 10 10)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 1674, (do
        let size :=
          (BitVec.slice __opcode 22 2)
        let i2h :=
          (BitVec.slice __opcode 20 1)
        let Zm :=
          (BitVec.slice __opcode 16 4)
        let U :=
          (BitVec.slice __opcode 12 1)
        let i2l :=
          (BitVec.slice __opcode 11 1)
        let T :=
          (BitVec.slice __opcode 10 1)
        let Zn :=
          (BitVec.slice __opcode 5 5)
        let Zd :=
          (BitVec.slice __opcode 0 5)
        (decode_SMULLB_Z_ZZi_D size i2h Zm
          U i2l T Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01000100101#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0xC#4 : (BitVec 4))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 10 10)) == (1#1 : (BitVec 1))))) : Bool) : Bool), 1675, (do
        let size :=
          (BitVec.slice __opcode 22 2)
        let i3h :=
          (BitVec.slice __opcode 19 2)
        let Zm :=
          (BitVec.slice __opcode 16 3)
        let U :=
          (BitVec.slice __opcode 12 1)
        let i3l :=
          (BitVec.slice __opcode 11 1)
        let T :=
          (BitVec.slice __opcode 10 1)
        let Zn :=
          (BitVec.slice __opcode 5 5)
        let Zd :=
          (BitVec.slice __opcode 0 5)
        (decode_SMULLT_Z_ZZi_S size
          i3h Zm U i3l T Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01000100111#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0xC#4 : (BitVec 4))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 10 10)) == (1#1 : (BitVec 1))))) : Bool) : Bool), 1676, (do
        let size :=
          (BitVec.slice __opcode
            22 2)
        let i2h :=
          (BitVec.slice __opcode
            20 1)
        let Zm :=
          (BitVec.slice __opcode
            16 4)
        let U :=
          (BitVec.slice __opcode
            12 1)
        let i2l :=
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
        (decode_SMULLT_Z_ZZi_D
          size i2h Zm U i2l T Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01000100101#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0xD#4 : (BitVec 4))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 10 10)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 1677, (do
        let size :=
          (BitVec.slice
            __opcode 22 2)
        let i3h :=
          (BitVec.slice
            __opcode 19 2)
        let Zm :=
          (BitVec.slice
            __opcode 16 3)
        let U :=
          (BitVec.slice
            __opcode 12 1)
        let i3l :=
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
        (decode_UMULLB_Z_ZZi_S
          size i3h Zm U i3l T
          Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01000100111#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0xD#4 : (BitVec 4))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 10 10)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 1678, (do
        let size :=
          (BitVec.slice
            __opcode 22 2)
        let i2h :=
          (BitVec.slice
            __opcode 20 1)
        let Zm :=
          (BitVec.slice
            __opcode 16 4)
        let U :=
          (BitVec.slice
            __opcode 12 1)
        let i2l :=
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
        (decode_UMULLB_Z_ZZi_D
          size i2h Zm U
          i2l T Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01000100101#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0xD#4 : (BitVec 4))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 10 10)) == (1#1 : (BitVec 1))))) : Bool) : Bool), 1679, (do
        let size :=
          (BitVec.slice
            __opcode
            22 2)
        let i3h :=
          (BitVec.slice
            __opcode
            19 2)
        let Zm :=
          (BitVec.slice
            __opcode
            16 3)
        let U :=
          (BitVec.slice
            __opcode
            12 1)
        let i3l :=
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
        (decode_UMULLT_Z_ZZi_S
          size i3h Zm
          U i3l T Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01000100111#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0xD#4 : (BitVec 4))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 10 10)) == (1#1 : (BitVec 1))))) : Bool) : Bool), 1680, (do
        let size :=
          (BitVec.slice
            __opcode
            22 2)
        let i2h :=
          (BitVec.slice
            __opcode
            20 1)
        let Zm :=
          (BitVec.slice
            __opcode
            16 4)
        let U :=
          (BitVec.slice
            __opcode
            12 1)
        let i2l :=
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
        (decode_UMULLT_Z_ZZi_D
          size i2h
          Zm U i2l
          T Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01000100101#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0x8#4 : (BitVec 4))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 10 10)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 1681, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let i3h :=
          (BitVec.slice
            __opcode
            19
            2)
        let Zm :=
          (BitVec.slice
            __opcode
            16
            3)
        let S :=
          (BitVec.slice
            __opcode
            13
            1)
        let U :=
          (BitVec.slice
            __opcode
            12
            1)
        let i3l :=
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
        let Zda :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_SMLALB_Z_ZZZi_S
          size
          i3h
          Zm S
          U
          i3l
          T Zn
          Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01000100111#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0x8#4 : (BitVec 4))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 10 10)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 1682, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let i2h :=
          (BitVec.slice
            __opcode
            20
            1)
        let Zm :=
          (BitVec.slice
            __opcode
            16
            4)
        let S :=
          (BitVec.slice
            __opcode
            13
            1)
        let U :=
          (BitVec.slice
            __opcode
            12
            1)
        let i2l :=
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
        let Zda :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_SMLALB_Z_ZZZi_D
          size
          i2h
          Zm
          S
          U
          i2l
          T
          Zn
          Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01000100101#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0x8#4 : (BitVec 4))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 10 10)) == (1#1 : (BitVec 1))))) : Bool) : Bool), 1683, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let i3h :=
          (BitVec.slice
            __opcode
            19
            2)
        let Zm :=
          (BitVec.slice
            __opcode
            16
            3)
        let S :=
          (BitVec.slice
            __opcode
            13
            1)
        let U :=
          (BitVec.slice
            __opcode
            12
            1)
        let i3l :=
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
        let Zda :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_SMLALT_Z_ZZZi_S
          size
          i3h
          Zm
          S
          U
          i3l
          T
          Zn
          Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01000100111#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0x8#4 : (BitVec 4))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 10 10)) == (1#1 : (BitVec 1))))) : Bool) : Bool), 1684, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let i2h :=
          (BitVec.slice
            __opcode
            20
            1)
        let Zm :=
          (BitVec.slice
            __opcode
            16
            4)
        let S :=
          (BitVec.slice
            __opcode
            13
            1)
        let U :=
          (BitVec.slice
            __opcode
            12
            1)
        let i2l :=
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
        let Zda :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_SMLALT_Z_ZZZi_D
          size
          i2h
          Zm
          S
          U
          i2l
          T
          Zn
          Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01000100101#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0x9#4 : (BitVec 4))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 10 10)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 1685, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let i3h :=
          (BitVec.slice
            __opcode
            19
            2)
        let Zm :=
          (BitVec.slice
            __opcode
            16
            3)
        let S :=
          (BitVec.slice
            __opcode
            13
            1)
        let U :=
          (BitVec.slice
            __opcode
            12
            1)
        let i3l :=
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
        let Zda :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_UMLALB_Z_ZZZi_S
          size
          i3h
          Zm
          S
          U
          i3l
          T
          Zn
          Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01000100111#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0x9#4 : (BitVec 4))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 10 10)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 1686, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let i2h :=
          (BitVec.slice
            __opcode
            20
            1)
        let Zm :=
          (BitVec.slice
            __opcode
            16
            4)
        let S :=
          (BitVec.slice
            __opcode
            13
            1)
        let U :=
          (BitVec.slice
            __opcode
            12
            1)
        let i2l :=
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
        let Zda :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_UMLALB_Z_ZZZi_D
          size
          i2h
          Zm
          S
          U
          i2l
          T
          Zn
          Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01000100101#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0x9#4 : (BitVec 4))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 10 10)) == (1#1 : (BitVec 1))))) : Bool) : Bool), 1687, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let i3h :=
          (BitVec.slice
            __opcode
            19
            2)
        let Zm :=
          (BitVec.slice
            __opcode
            16
            3)
        let S :=
          (BitVec.slice
            __opcode
            13
            1)
        let U :=
          (BitVec.slice
            __opcode
            12
            1)
        let i3l :=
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
        let Zda :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_UMLALT_Z_ZZZi_S
          size
          i3h
          Zm
          S
          U
          i3l
          T
          Zn
          Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01000100111#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0x9#4 : (BitVec 4))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 10 10)) == (1#1 : (BitVec 1))))) : Bool) : Bool), 1688, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let i2h :=
          (BitVec.slice
            __opcode
            20
            1)
        let Zm :=
          (BitVec.slice
            __opcode
            16
            4)
        let S :=
          (BitVec.slice
            __opcode
            13
            1)
        let U :=
          (BitVec.slice
            __opcode
            12
            1)
        let i2l :=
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
        let Zda :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_UMLALT_Z_ZZZi_D
          size
          i2h
          Zm
          S
          U
          i2l
          T
          Zn
          Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01000100101#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0xA#4 : (BitVec 4))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 10 10)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 1689, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let i3h :=
          (BitVec.slice
            __opcode
            19
            2)
        let Zm :=
          (BitVec.slice
            __opcode
            16
            3)
        let S :=
          (BitVec.slice
            __opcode
            13
            1)
        let U :=
          (BitVec.slice
            __opcode
            12
            1)
        let i3l :=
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
        let Zda :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_SMLSLB_Z_ZZZi_S
          size
          i3h
          Zm
          S
          U
          i3l
          T
          Zn
          Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01000100111#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0xA#4 : (BitVec 4))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 10 10)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 1690, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let i2h :=
          (BitVec.slice
            __opcode
            20
            1)
        let Zm :=
          (BitVec.slice
            __opcode
            16
            4)
        let S :=
          (BitVec.slice
            __opcode
            13
            1)
        let U :=
          (BitVec.slice
            __opcode
            12
            1)
        let i2l :=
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
        let Zda :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_SMLSLB_Z_ZZZi_D
          size
          i2h
          Zm
          S
          U
          i2l
          T
          Zn
          Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01000100101#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0xA#4 : (BitVec 4))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 10 10)) == (1#1 : (BitVec 1))))) : Bool) : Bool), 1691, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let i3h :=
          (BitVec.slice
            __opcode
            19
            2)
        let Zm :=
          (BitVec.slice
            __opcode
            16
            3)
        let S :=
          (BitVec.slice
            __opcode
            13
            1)
        let U :=
          (BitVec.slice
            __opcode
            12
            1)
        let i3l :=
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
        let Zda :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_SMLSLT_Z_ZZZi_S
          size
          i3h
          Zm
          S
          U
          i3l
          T
          Zn
          Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01000100111#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0xA#4 : (BitVec 4))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 10 10)) == (1#1 : (BitVec 1))))) : Bool) : Bool), 1692, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let i2h :=
          (BitVec.slice
            __opcode
            20
            1)
        let Zm :=
          (BitVec.slice
            __opcode
            16
            4)
        let S :=
          (BitVec.slice
            __opcode
            13
            1)
        let U :=
          (BitVec.slice
            __opcode
            12
            1)
        let i2l :=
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
        let Zda :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_SMLSLT_Z_ZZZi_D
          size
          i2h
          Zm
          S
          U
          i2l
          T
          Zn
          Zda)
        (pure false))⟩ ]

end
end IsaWitness.Std.Cycle.RegistryV2.Model
