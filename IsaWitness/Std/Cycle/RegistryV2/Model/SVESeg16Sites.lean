/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Site
public import ArmFull.Fn.M1090

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.exception

def sVESeg16Sites (__opcode : BitVec 32) : List (Site Bool) := [
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01000100101#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0xB#4 : (BitVec 4))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 10 10)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 1693, (do
        let size := (BitVec.slice __opcode 22 2)
        let i3h := (BitVec.slice __opcode 19 2)
        let Zm := (BitVec.slice __opcode 16 3)
        let S := (BitVec.slice __opcode 13 1)
        let U := (BitVec.slice __opcode 12 1)
        let i3l := (BitVec.slice __opcode 11 1)
        let T := (BitVec.slice __opcode 10 1)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zda := (BitVec.slice __opcode 0 5)
        (decode_UMLSLB_Z_ZZZi_S size i3h Zm S U i3l T Zn Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01000100111#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0xB#4 : (BitVec 4))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 10 10)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 1694, (do
        let size := (BitVec.slice __opcode 22 2)
        let i2h := (BitVec.slice __opcode 20 1)
        let Zm := (BitVec.slice __opcode 16 4)
        let S := (BitVec.slice __opcode 13 1)
        let U := (BitVec.slice __opcode 12 1)
        let i2l := (BitVec.slice __opcode 11 1)
        let T := (BitVec.slice __opcode 10 1)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zda := (BitVec.slice __opcode 0 5)
        (decode_UMLSLB_Z_ZZZi_D size i2h Zm S U i2l T Zn Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01000100101#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0xB#4 : (BitVec 4))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 10 10)) == (1#1 : (BitVec 1))))) : Bool) : Bool), 1695, (do
        let size := (BitVec.slice __opcode 22 2)
        let i3h := (BitVec.slice __opcode 19 2)
        let Zm := (BitVec.slice __opcode 16 3)
        let S := (BitVec.slice __opcode 13 1)
        let U := (BitVec.slice __opcode 12 1)
        let i3l := (BitVec.slice __opcode 11 1)
        let T := (BitVec.slice __opcode 10 1)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zda := (BitVec.slice __opcode 0 5)
        (decode_UMLSLT_Z_ZZZi_S size i3h Zm S U i3l T Zn Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01000100111#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0xB#4 : (BitVec 4))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 10 10)) == (1#1 : (BitVec 1))))) : Bool) : Bool), 1696, (do
        let size := (BitVec.slice __opcode 22 2)
        let i2h := (BitVec.slice __opcode 20 1)
        let Zm := (BitVec.slice __opcode 16 4)
        let S := (BitVec.slice __opcode 13 1)
        let U := (BitVec.slice __opcode 12 1)
        let i2l := (BitVec.slice __opcode 11 1)
        let T := (BitVec.slice __opcode 10 1)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zda := (BitVec.slice __opcode 0 5)
        (decode_UMLSLT_Z_ZZZi_D size i2h Zm S U i2l T Zn Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01000100101#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0xE#4 : (BitVec 4))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 10 10)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 1697, (do
        let size := (BitVec.slice __opcode 22 2)
        let i3h := (BitVec.slice __opcode 19 2)
        let Zm := (BitVec.slice __opcode 16 3)
        let i3l := (BitVec.slice __opcode 11 1)
        let T := (BitVec.slice __opcode 10 1)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_SQDMULLB_Z_ZZi_S size i3h Zm i3l T Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01000100111#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0xE#4 : (BitVec 4))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 10 10)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 1698, (do
        let size := (BitVec.slice __opcode 22 2)
        let i2h := (BitVec.slice __opcode 20 1)
        let Zm := (BitVec.slice __opcode 16 4)
        let i2l := (BitVec.slice __opcode 11 1)
        let T := (BitVec.slice __opcode 10 1)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_SQDMULLB_Z_ZZi_D size i2h Zm i2l T Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01000100101#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0xE#4 : (BitVec 4))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 10 10)) == (1#1 : (BitVec 1))))) : Bool) : Bool), 1699, (do
        let size := (BitVec.slice __opcode 22 2)
        let i3h := (BitVec.slice __opcode 19 2)
        let Zm := (BitVec.slice __opcode 16 3)
        let i3l := (BitVec.slice __opcode 11 1)
        let T := (BitVec.slice __opcode 10 1)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_SQDMULLT_Z_ZZi_S size i3h Zm i3l T Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01000100111#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0xE#4 : (BitVec 4))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 10 10)) == (1#1 : (BitVec 1))))) : Bool) : Bool), 1700, (do
        let size := (BitVec.slice __opcode 22 2)
        let i2h := (BitVec.slice __opcode 20 1)
        let Zm := (BitVec.slice __opcode 16 4)
        let i2l := (BitVec.slice __opcode 11 1)
        let T := (BitVec.slice __opcode 10 1)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_SQDMULLT_Z_ZZi_D size i2h Zm i2l T Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01000100101#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0x2#4 : (BitVec 4))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 10 10)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 1701, (do
        let size := (BitVec.slice __opcode 22 2)
        let i3h := (BitVec.slice __opcode 19 2)
        let Zm := (BitVec.slice __opcode 16 3)
        let S := (BitVec.slice __opcode 12 1)
        let i3l := (BitVec.slice __opcode 11 1)
        let T := (BitVec.slice __opcode 10 1)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zda := (BitVec.slice __opcode 0 5)
        (decode_SQDMLALB_Z_ZZZi_S size i3h Zm S i3l T Zn Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01000100111#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0x2#4 : (BitVec 4))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 10 10)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 1702, (do
        let size := (BitVec.slice __opcode 22 2)
        let i2h := (BitVec.slice __opcode 20 1)
        let Zm := (BitVec.slice __opcode 16 4)
        let S := (BitVec.slice __opcode 12 1)
        let i2l := (BitVec.slice __opcode 11 1)
        let T := (BitVec.slice __opcode 10 1)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zda := (BitVec.slice __opcode 0 5)
        (decode_SQDMLALB_Z_ZZZi_D size i2h Zm S i2l T Zn Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01000100101#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0x2#4 : (BitVec 4))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 10 10)) == (1#1 : (BitVec 1))))) : Bool) : Bool), 1703, (do
        let size := (BitVec.slice __opcode 22 2)
        let i3h := (BitVec.slice __opcode 19 2)
        let Zm := (BitVec.slice __opcode 16 3)
        let S := (BitVec.slice __opcode 12 1)
        let i3l := (BitVec.slice __opcode 11 1)
        let T := (BitVec.slice __opcode 10 1)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zda := (BitVec.slice __opcode 0 5)
        (decode_SQDMLALT_Z_ZZZi_S size i3h Zm S i3l T Zn Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01000100111#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0x2#4 : (BitVec 4))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 10 10)) == (1#1 : (BitVec 1))))) : Bool) : Bool), 1704, (do
        let size := (BitVec.slice __opcode 22 2)
        let i2h := (BitVec.slice __opcode 20 1)
        let Zm := (BitVec.slice __opcode 16 4)
        let S := (BitVec.slice __opcode 12 1)
        let i2l := (BitVec.slice __opcode 11 1)
        let T := (BitVec.slice __opcode 10 1)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zda := (BitVec.slice __opcode 0 5)
        (decode_SQDMLALT_Z_ZZZi_D size i2h Zm S i2l T Zn
          Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01000100101#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0x3#4 : (BitVec 4))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 10 10)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 1705, (do
        let size := (BitVec.slice __opcode 22 2)
        let i3h := (BitVec.slice __opcode 19 2)
        let Zm := (BitVec.slice __opcode 16 3)
        let S := (BitVec.slice __opcode 12 1)
        let i3l := (BitVec.slice __opcode 11 1)
        let T := (BitVec.slice __opcode 10 1)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zda := (BitVec.slice __opcode 0 5)
        (decode_SQDMLSLB_Z_ZZZi_S size i3h Zm S i3l T
          Zn Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01000100111#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0x3#4 : (BitVec 4))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 10 10)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 1706, (do
        let size := (BitVec.slice __opcode 22 2)
        let i2h := (BitVec.slice __opcode 20 1)
        let Zm := (BitVec.slice __opcode 16 4)
        let S := (BitVec.slice __opcode 12 1)
        let i2l := (BitVec.slice __opcode 11 1)
        let T := (BitVec.slice __opcode 10 1)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zda := (BitVec.slice __opcode 0 5)
        (decode_SQDMLSLB_Z_ZZZi_D size i2h Zm S
          i2l T Zn Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01000100101#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0x3#4 : (BitVec 4))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 10 10)) == (1#1 : (BitVec 1))))) : Bool) : Bool), 1707, (do
        let size :=
          (BitVec.slice __opcode 22 2)
        let i3h :=
          (BitVec.slice __opcode 19 2)
        let Zm := (BitVec.slice __opcode 16 3)
        let S := (BitVec.slice __opcode 12 1)
        let i3l :=
          (BitVec.slice __opcode 11 1)
        let T := (BitVec.slice __opcode 10 1)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zda := (BitVec.slice __opcode 0 5)
        (decode_SQDMLSLT_Z_ZZZi_S size i3h Zm
          S i3l T Zn Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01000100111#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0x3#4 : (BitVec 4))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 10 10)) == (1#1 : (BitVec 1))))) : Bool) : Bool), 1708, (do
        let size :=
          (BitVec.slice __opcode 22 2)
        let i2h :=
          (BitVec.slice __opcode 20 1)
        let Zm :=
          (BitVec.slice __opcode 16 4)
        let S :=
          (BitVec.slice __opcode 12 1)
        let i2l :=
          (BitVec.slice __opcode 11 1)
        let T :=
          (BitVec.slice __opcode 10 1)
        let Zn :=
          (BitVec.slice __opcode 5 5)
        let Zda :=
          (BitVec.slice __opcode 0 5)
        (decode_SQDMLSLT_Z_ZZZi_D size i2h
          Zm S i2l T Zn Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x44#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000010#6 : (BitVec 6))))) : Bool) : Bool), 1709, (do
        let size :=
          (BitVec.slice __opcode 22 2)
        let Zm :=
          (BitVec.slice __opcode 16 5)
        let S :=
          (BitVec.slice __opcode 10 1)
        let Zn :=
          (BitVec.slice __opcode 5 5)
        let Zda :=
          (BitVec.slice __opcode 0 5)
        (decode_SQDMLALBT_Z_ZZZ__ size
          Zm S Zn Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x44#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000011#6 : (BitVec 6))))) : Bool) : Bool), 1710, (do
        let size :=
          (BitVec.slice __opcode
            22 2)
        let Zm :=
          (BitVec.slice __opcode
            16 5)
        let S :=
          (BitVec.slice __opcode
            10 1)
        let Zn :=
          (BitVec.slice __opcode 5
            5)
        let Zda :=
          (BitVec.slice __opcode 0
            5)
        (decode_SQDMLSLBT_Z_ZZZ__
          size Zm S Zn Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b010001000#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111101#6 : (BitVec 6))))) : Bool) : Bool), 1711, (do
        let i3h :=
          (BitVec.slice
            __opcode 22 1)
        let i3l :=
          (BitVec.slice
            __opcode 19 2)
        let Zm :=
          (BitVec.slice
            __opcode 16 3)
        let R :=
          (BitVec.slice
            __opcode 10 1)
        let Zn :=
          (BitVec.slice
            __opcode 5 5)
        let Zd :=
          (BitVec.slice
            __opcode 0 5)
        (decode_SQRDMULH_Z_ZZi_H
          i3h i3l Zm R Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01000100101#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111101#6 : (BitVec 6)))) : Bool) : Bool), 1712, (do
        let size :=
          (BitVec.slice
            __opcode 22 2)
        let i2 :=
          (BitVec.slice
            __opcode 19 2)
        let Zm :=
          (BitVec.slice
            __opcode 16 3)
        let R :=
          (BitVec.slice
            __opcode 10 1)
        let Zn :=
          (BitVec.slice
            __opcode 5 5)
        let Zd :=
          (BitVec.slice
            __opcode 0 5)
        (decode_SQRDMULH_Z_ZZi_S
          size i2 Zm R Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01000100111#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111101#6 : (BitVec 6)))) : Bool) : Bool), 1713, (do
        let size :=
          (BitVec.slice
            __opcode
            22 2)
        let i1 :=
          (BitVec.slice
            __opcode
            20 1)
        let Zm :=
          (BitVec.slice
            __opcode
            16 4)
        let R :=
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
        (decode_SQRDMULH_Z_ZZi_D
          size i1 Zm R
          Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b010001000#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000100#6 : (BitVec 6))))) : Bool) : Bool), 1714, (do
        let i3h :=
          (BitVec.slice
            __opcode
            22 1)
        let i3l :=
          (BitVec.slice
            __opcode
            19 2)
        let Zm :=
          (BitVec.slice
            __opcode
            16 3)
        let S :=
          (BitVec.slice
            __opcode
            10 1)
        let Zn :=
          (BitVec.slice
            __opcode
            5 5)
        let Zda :=
          (BitVec.slice
            __opcode
            0 5)
        (decode_SQRDMLAH_Z_ZZZi_H
          i3h i3l
          Zm S Zn
          Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01000100101#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000100#6 : (BitVec 6)))) : Bool) : Bool), 1715, (do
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
        let S :=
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
        (decode_SQRDMLAH_Z_ZZZi_S
          size
          i2
          Zm S
          Zn
          Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01000100111#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000100#6 : (BitVec 6)))) : Bool) : Bool), 1716, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let i1 :=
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
        (decode_SQRDMLAH_Z_ZZZi_D
          size
          i1
          Zm
          S
          Zn
          Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b010001000#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000101#6 : (BitVec 6))))) : Bool) : Bool), 1717, (do
        let i3h :=
          (BitVec.slice
            __opcode
            22
            1)
        let i3l :=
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
        (decode_SQRDMLSH_Z_ZZZi_H
          i3h
          i3l
          Zm
          S
          Zn
          Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01000100101#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000101#6 : (BitVec 6)))) : Bool) : Bool), 1718, (do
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
        let S :=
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
        (decode_SQRDMLSH_Z_ZZZi_S
          size
          i2
          Zm
          S
          Zn
          Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01000100111#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000101#6 : (BitVec 6)))) : Bool) : Bool), 1719, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let i1 :=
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
        (decode_SQRDMLSH_Z_ZZZi_D
          size
          i1
          Zm
          S
          Zn
          Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x44#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b010000100#9 : (BitVec 9)))) : Bool) : Bool), 1720, (do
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
        let S :=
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
        (decode_SHADD_Z_P_ZZ__
          size
          R
          S
          U
          Pg
          Zm
          Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x44#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b010010100#9 : (BitVec 9)))) : Bool) : Bool), 1721, (do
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
        let S :=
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
        (decode_SHSUB_Z_P_ZZ__
          size
          R
          S
          U
          Pg
          Zm
          Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x44#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b010110100#9 : (BitVec 9)))) : Bool) : Bool), 1722, (do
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
        let S :=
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
        (decode_SHSUBR_Z_P_ZZ__
          size
          R
          S
          U
          Pg
          Zm
          Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x44#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b010100100#9 : (BitVec 9)))) : Bool) : Bool), 1723, (do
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
        let S :=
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
        (decode_SRHADD_Z_P_ZZ__
          size
          R
          S
          U
          Pg
          Zm
          Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x44#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b010001100#9 : (BitVec 9)))) : Bool) : Bool), 1724, (do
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
        let S :=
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
        (decode_UHADD_Z_P_ZZ__
          size
          R
          S
          U
          Pg
          Zm
          Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x44#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b010011100#9 : (BitVec 9)))) : Bool) : Bool), 1725, (do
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
        let S :=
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
        (decode_UHSUB_Z_P_ZZ__
          size
          R
          S
          U
          Pg
          Zm
          Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x44#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b010111100#9 : (BitVec 9)))) : Bool) : Bool), 1726, (do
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
        let S :=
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
        (decode_UHSUBR_Z_P_ZZ__
          size
          R
          S
          U
          Pg
          Zm
          Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x44#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b010101100#9 : (BitVec 9)))) : Bool) : Bool), 1727, (do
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
        let S :=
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
        (decode_URHADD_Z_P_ZZ__
          size
          R
          S
          U
          Pg
          Zm
          Zdn)
        (pure false))⟩ ]

end
end IsaWitness.Std.Cycle.RegistryV2.Model
