/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Site
public import ArmFull.Fn.M1114

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.exception

def sVESeg13Sites (__opcode : BitVec 32) : List (Site Bool) := [
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x45#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b011000#6 : (BitVec 6))))) : Bool) : Bool), 1588, (do
        let size := (BitVec.slice __opcode 22 2)
        let Zm := (BitVec.slice __opcode 16 5)
        let U := (BitVec.slice __opcode 11 1)
        let T := (BitVec.slice __opcode 10 1)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_SQDMULLB_Z_ZZ__ size Zm U T Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x44#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b010001#6 : (BitVec 6))))) : Bool) : Bool), 1589, (do
        let size := (BitVec.slice __opcode 22 2)
        let Zm := (BitVec.slice __opcode 16 5)
        let S := (BitVec.slice __opcode 12 1)
        let U := (BitVec.slice __opcode 11 1)
        let T := (BitVec.slice __opcode 10 1)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zda := (BitVec.slice __opcode 0 5)
        (decode_SMLALT_Z_ZZZ__ size Zm S U T Zn Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x44#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b010000#6 : (BitVec 6))))) : Bool) : Bool), 1590, (do
        let size := (BitVec.slice __opcode 22 2)
        let Zm := (BitVec.slice __opcode 16 5)
        let S := (BitVec.slice __opcode 12 1)
        let U := (BitVec.slice __opcode 11 1)
        let T := (BitVec.slice __opcode 10 1)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zda := (BitVec.slice __opcode 0 5)
        (decode_SMLALB_Z_ZZZ__ size Zm S U T Zn Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x44#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b010011#6 : (BitVec 6))))) : Bool) : Bool), 1591, (do
        let size := (BitVec.slice __opcode 22 2)
        let Zm := (BitVec.slice __opcode 16 5)
        let S := (BitVec.slice __opcode 12 1)
        let U := (BitVec.slice __opcode 11 1)
        let T := (BitVec.slice __opcode 10 1)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zda := (BitVec.slice __opcode 0 5)
        (decode_UMLALT_Z_ZZZ__ size Zm S U T Zn Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x44#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b010010#6 : (BitVec 6))))) : Bool) : Bool), 1592, (do
        let size := (BitVec.slice __opcode 22 2)
        let Zm := (BitVec.slice __opcode 16 5)
        let S := (BitVec.slice __opcode 12 1)
        let U := (BitVec.slice __opcode 11 1)
        let T := (BitVec.slice __opcode 10 1)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zda := (BitVec.slice __opcode 0 5)
        (decode_UMLALB_Z_ZZZ__ size Zm S U T Zn Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x44#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b011001#6 : (BitVec 6))))) : Bool) : Bool), 1593, (do
        let size := (BitVec.slice __opcode 22 2)
        let Zm := (BitVec.slice __opcode 16 5)
        let S := (BitVec.slice __opcode 11 1)
        let T := (BitVec.slice __opcode 10 1)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zda := (BitVec.slice __opcode 0 5)
        (decode_SQDMLALT_Z_ZZZ__ size Zm S T Zn Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x44#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b011000#6 : (BitVec 6))))) : Bool) : Bool), 1594, (do
        let size := (BitVec.slice __opcode 22 2)
        let Zm := (BitVec.slice __opcode 16 5)
        let S := (BitVec.slice __opcode 11 1)
        let T := (BitVec.slice __opcode 10 1)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zda := (BitVec.slice __opcode 0 5)
        (decode_SQDMLALB_Z_ZZZ__ size Zm S T Zn Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x44#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b010101#6 : (BitVec 6))))) : Bool) : Bool), 1595, (do
        let size := (BitVec.slice __opcode 22 2)
        let Zm := (BitVec.slice __opcode 16 5)
        let S := (BitVec.slice __opcode 12 1)
        let U := (BitVec.slice __opcode 11 1)
        let T := (BitVec.slice __opcode 10 1)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zda := (BitVec.slice __opcode 0 5)
        (decode_SMLSLT_Z_ZZZ__ size Zm S U T Zn Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x44#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b010100#6 : (BitVec 6))))) : Bool) : Bool), 1596, (do
        let size := (BitVec.slice __opcode 22 2)
        let Zm := (BitVec.slice __opcode 16 5)
        let S := (BitVec.slice __opcode 12 1)
        let U := (BitVec.slice __opcode 11 1)
        let T := (BitVec.slice __opcode 10 1)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zda := (BitVec.slice __opcode 0 5)
        (decode_SMLSLB_Z_ZZZ__ size Zm S U T Zn Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x44#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b010111#6 : (BitVec 6))))) : Bool) : Bool), 1597, (do
        let size := (BitVec.slice __opcode 22 2)
        let Zm := (BitVec.slice __opcode 16 5)
        let S := (BitVec.slice __opcode 12 1)
        let U := (BitVec.slice __opcode 11 1)
        let T := (BitVec.slice __opcode 10 1)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zda := (BitVec.slice __opcode 0 5)
        (decode_UMLSLT_Z_ZZZ__ size Zm S U T Zn Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x44#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b010110#6 : (BitVec 6))))) : Bool) : Bool), 1598, (do
        let size := (BitVec.slice __opcode 22 2)
        let Zm := (BitVec.slice __opcode 16 5)
        let S := (BitVec.slice __opcode 12 1)
        let U := (BitVec.slice __opcode 11 1)
        let T := (BitVec.slice __opcode 10 1)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zda := (BitVec.slice __opcode 0 5)
        (decode_UMLSLB_Z_ZZZ__ size Zm S U T Zn Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x44#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b011011#6 : (BitVec 6))))) : Bool) : Bool), 1599, (do
        let size := (BitVec.slice __opcode 22 2)
        let Zm := (BitVec.slice __opcode 16 5)
        let S := (BitVec.slice __opcode 11 1)
        let T := (BitVec.slice __opcode 10 1)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zda := (BitVec.slice __opcode 0 5)
        (decode_SQDMLSLT_Z_ZZZ__ size Zm S T Zn Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x44#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b011010#6 : (BitVec 6))))) : Bool) : Bool), 1600, (do
        let size := (BitVec.slice __opcode 22 2)
        let Zm := (BitVec.slice __opcode 16 5)
        let S := (BitVec.slice __opcode 11 1)
        let T := (BitVec.slice __opcode 10 1)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zda := (BitVec.slice __opcode 0 5)
        (decode_SQDMLSLB_Z_ZZZ__ size Zm S T Zn Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x45#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b110001#6 : (BitVec 6))))) : Bool) : Bool), 1601, (do
        let size := (BitVec.slice __opcode 22 2)
        let Zm := (BitVec.slice __opcode 16 5)
        let U := (BitVec.slice __opcode 11 1)
        let T := (BitVec.slice __opcode 10 1)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zda := (BitVec.slice __opcode 0 5)
        (decode_SABALT_Z_ZZZ__ size Zm U T Zn Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x45#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b110000#6 : (BitVec 6))))) : Bool) : Bool), 1602, (do
        let size :=
          (BitVec.slice __opcode 22 2)
        let Zm := (BitVec.slice __opcode 16 5)
        let U := (BitVec.slice __opcode 11 1)
        let T := (BitVec.slice __opcode 10 1)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zda := (BitVec.slice __opcode 0 5)
        (decode_SABALB_Z_ZZZ__ size Zm U T Zn
          Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x45#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b110011#6 : (BitVec 6))))) : Bool) : Bool), 1603, (do
        let size :=
          (BitVec.slice __opcode 22 2)
        let Zm :=
          (BitVec.slice __opcode 16 5)
        let U :=
          (BitVec.slice __opcode 11 1)
        let T :=
          (BitVec.slice __opcode 10 1)
        let Zn :=
          (BitVec.slice __opcode 5 5)
        let Zda :=
          (BitVec.slice __opcode 0 5)
        (decode_UABALT_Z_ZZZ__ size Zm U T
          Zn Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x45#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b110010#6 : (BitVec 6))))) : Bool) : Bool), 1604, (do
        let size :=
          (BitVec.slice __opcode 22 2)
        let Zm :=
          (BitVec.slice __opcode 16 5)
        let U :=
          (BitVec.slice __opcode 11 1)
        let T :=
          (BitVec.slice __opcode 10 1)
        let Zn :=
          (BitVec.slice __opcode 5 5)
        let Zda :=
          (BitVec.slice __opcode 0 5)
        (decode_UABALB_Z_ZZZ__ size Zm
          U T Zn Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x45#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111110#6 : (BitVec 6))))) : Bool) : Bool), 1605, (do
        let size :=
          (BitVec.slice __opcode
            22 2)
        let Zm :=
          (BitVec.slice __opcode
            16 5)
        let U :=
          (BitVec.slice __opcode
            10 1)
        let Zn :=
          (BitVec.slice __opcode 5
            5)
        let Zda :=
          (BitVec.slice __opcode 0
            5)
        (decode_SABA_Z_ZZZ__ size
          Zm U Zn Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x45#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111111#6 : (BitVec 6))))) : Bool) : Bool), 1606, (do
        let size :=
          (BitVec.slice
            __opcode 22 2)
        let Zm :=
          (BitVec.slice
            __opcode 16 5)
        let U :=
          (BitVec.slice
            __opcode 10 1)
        let Zn :=
          (BitVec.slice
            __opcode 5 5)
        let Zda :=
          (BitVec.slice
            __opcode 0 5)
        (decode_UABA_Z_ZZZ__
          size Zm U Zn Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x45#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b010001#6 : (BitVec 6))))) : Bool) : Bool), 1607, (do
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
        (decode_SADDWT_Z_ZZ__
          size Zm S U T Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x45#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b010000#6 : (BitVec 6))))) : Bool) : Bool), 1608, (do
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
        (decode_SADDWB_Z_ZZ__
          size Zm S U
          T Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x45#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b010011#6 : (BitVec 6))))) : Bool) : Bool), 1609, (do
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
        (decode_UADDWT_Z_ZZ__
          size Zm
          S U T Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x45#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b010010#6 : (BitVec 6))))) : Bool) : Bool), 1610, (do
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
        (decode_UADDWB_Z_ZZ__
          size
          Zm S
          U T
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x45#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b010101#6 : (BitVec 6))))) : Bool) : Bool), 1611, (do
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
        (decode_SSUBWT_Z_ZZ__
          size
          Zm
          S
          U
          T
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x45#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b010100#6 : (BitVec 6))))) : Bool) : Bool), 1612, (do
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
        (decode_SSUBWB_Z_ZZ__
          size
          Zm
          S
          U
          T
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x45#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b010111#6 : (BitVec 6))))) : Bool) : Bool), 1613, (do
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
        (decode_USUBWT_Z_ZZ__
          size
          Zm
          S
          U
          T
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x45#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b010110#6 : (BitVec 6))))) : Bool) : Bool), 1614, (do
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
        (decode_USUBWB_Z_ZZ__
          size
          Zm
          S
          U
          T
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b00000100001#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b011001#6 : (BitVec 6)))) : Bool) : Bool), 1615, (do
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
        (decode_PMUL_Z_ZZ__
          size
          Zm
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x45#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b011011#6 : (BitVec 6))))) : Bool) : Bool), 1616, (do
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
        (decode_PMULLT_Z_ZZ__
          size
          Zm
          U
          T
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x45#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b011010#6 : (BitVec 6))))) : Bool) : Bool), 1617, (do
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
        (decode_PMULLB_Z_ZZ__
          size
          Zm
          U
          T
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01000101000#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b011011#6 : (BitVec 6)))) : Bool) : Bool), 1618, (do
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
        (decode_PMULLT_Z_ZZ_Q
          size
          Zm
          U
          T
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01000101000#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b011010#6 : (BitVec 6)))) : Bool) : Bool), 1619, (do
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
        (decode_PMULLB_Z_ZZ_Q
          size
          Zm
          U
          T
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x44#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b001000100#9 : (BitVec 9)))) : Bool) : Bool), 1620, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let Q :=
          (BitVec.slice
            __opcode
            19
            1)
        let R :=
          (BitVec.slice
            __opcode
            18
            1)
        let N :=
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
        (decode_SQSHL_Z_P_ZZ__
          size
          Q
          R
          N
          U
          Pg
          Zm
          Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x44#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b001001100#9 : (BitVec 9)))) : Bool) : Bool), 1621, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let Q :=
          (BitVec.slice
            __opcode
            19
            1)
        let R :=
          (BitVec.slice
            __opcode
            18
            1)
        let N :=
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
        (decode_UQSHL_Z_P_ZZ__
          size
          Q
          R
          N
          U
          Pg
          Zm
          Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x44#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b000010100#9 : (BitVec 9)))) : Bool) : Bool), 1622, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let Q :=
          (BitVec.slice
            __opcode
            19
            1)
        let R :=
          (BitVec.slice
            __opcode
            18
            1)
        let N :=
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
        (decode_SRSHL_Z_P_ZZ__
          size
          Q
          R
          N
          U
          Pg
          Zm
          Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x44#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b000011100#9 : (BitVec 9)))) : Bool) : Bool), 1623, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let Q :=
          (BitVec.slice
            __opcode
            19
            1)
        let R :=
          (BitVec.slice
            __opcode
            18
            1)
        let N :=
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
        (decode_URSHL_Z_P_ZZ__
          size
          Q
          R
          N
          U
          Pg
          Zm
          Zdn)
        (pure false))⟩ ]

end
end IsaWitness.Std.Cycle.RegistryV2.Model
