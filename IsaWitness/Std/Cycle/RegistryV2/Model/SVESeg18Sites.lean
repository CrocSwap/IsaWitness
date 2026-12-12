/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Site
public import ArmFull.Fn.M1116

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.exception

def sVESeg18Sites (__opcode : BitVec 32) : List (Site Bool) := [
    ⟨((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b0100010100100011111000#22 : (BitVec 22))) : Bool) : Bool), 1770, (do
        let size := (BitVec.slice __opcode 22 2)
        let Zm := (BitVec.slice __opcode 5 5)
        let Zdn := (BitVec.slice __opcode 0 5)
        (decode_SM4E_Z_ZZ__ size Zm Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01000101001#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111100#6 : (BitVec 6)))) : Bool) : Bool), 1771, (do
        let size := (BitVec.slice __opcode 22 2)
        let Zm := (BitVec.slice __opcode 16 5)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_SM4EKEY_Z_ZZ__ size Zm Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001101#6 : (BitVec 6))))) : Bool) : Bool), 1772, (do
        let tszh := (BitVec.slice __opcode 22 2)
        let tszl := (BitVec.slice __opcode 19 2)
        let imm3 := (BitVec.slice __opcode 16 3)
        let Zm := (BitVec.slice __opcode 5 5)
        let Zdn := (BitVec.slice __opcode 0 5)
        (decode_XAR_Z_ZZI__ tszh tszl imm3 Zm Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b00000100011#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001110#6 : (BitVec 6)))) : Bool) : Bool), 1773, (do
        let Zm := (BitVec.slice __opcode 16 5)
        let Zk := (BitVec.slice __opcode 5 5)
        let Zdn := (BitVec.slice __opcode 0 5)
        (decode_BCAX_Z_ZZZ__ Zm Zk Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b00000100001#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001110#6 : (BitVec 6)))) : Bool) : Bool), 1774, (do
        let Zm := (BitVec.slice __opcode 16 5)
        let Zk := (BitVec.slice __opcode 5 5)
        let Zdn := (BitVec.slice __opcode 0 5)
        (decode_EOR3_Z_ZZZ__ Zm Zk Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b00000100001#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001111#6 : (BitVec 6)))) : Bool) : Bool), 1775, (do
        let Zm := (BitVec.slice __opcode 16 5)
        let Zk := (BitVec.slice __opcode 5 5)
        let Zdn := (BitVec.slice __opcode 0 5)
        (decode_BSL_Z_ZZZ__ Zm Zk Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b00000100011#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001111#6 : (BitVec 6)))) : Bool) : Bool), 1776, (do
        let Zm := (BitVec.slice __opcode 16 5)
        let Zk := (BitVec.slice __opcode 5 5)
        let Zdn := (BitVec.slice __opcode 0 5)
        (decode_BSL1N_Z_ZZZ__ Zm Zk Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b00000100101#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001111#6 : (BitVec 6)))) : Bool) : Bool), 1777, (do
        let Zm := (BitVec.slice __opcode 16 5)
        let Zk := (BitVec.slice __opcode 5 5)
        let Zdn := (BitVec.slice __opcode 0 5)
        (decode_BSL2N_Z_ZZZ__ Zm Zk Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b00000100111#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001111#6 : (BitVec 6)))) : Bool) : Bool), 1778, (do
        let Zm := (BitVec.slice __opcode 16 5)
        let Zk := (BitVec.slice __opcode 5 5)
        let Zdn := (BitVec.slice __opcode 0 5)
        (decode_NBSL_Z_ZZZ__ Zm Zk Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b010001010#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b110100#6 : (BitVec 6))))) : Bool) : Bool), 1779, (do
        let sz := (BitVec.slice __opcode 22 1)
        let Zm := (BitVec.slice __opcode 16 5)
        let T := (BitVec.slice __opcode 10 1)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zda := (BitVec.slice __opcode 0 5)
        (decode_ADCLB_Z_ZZZ__ sz Zm T Zn Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b010001010#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b110101#6 : (BitVec 6))))) : Bool) : Bool), 1780, (do
        let sz := (BitVec.slice __opcode 22 1)
        let Zm := (BitVec.slice __opcode 16 5)
        let T := (BitVec.slice __opcode 10 1)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zda := (BitVec.slice __opcode 0 5)
        (decode_ADCLT_Z_ZZZ__ sz Zm T Zn Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b010001011#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b110100#6 : (BitVec 6))))) : Bool) : Bool), 1781, (do
        let sz := (BitVec.slice __opcode 22 1)
        let Zm := (BitVec.slice __opcode 16 5)
        let T := (BitVec.slice __opcode 10 1)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zda := (BitVec.slice __opcode 0 5)
        (decode_SBCLB_Z_ZZZ__ sz Zm T Zn Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b010001011#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b110101#6 : (BitVec 6))))) : Bool) : Bool), 1782, (do
        let sz := (BitVec.slice __opcode 22 1)
        let Zm := (BitVec.slice __opcode 16 5)
        let T := (BitVec.slice __opcode 10 1)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zda := (BitVec.slice __opcode 0 5)
        (decode_SBCLT_Z_ZZZ__ sz Zm T Zn Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b011010#6 : (BitVec 6))))) : Bool) : Bool), 1783, (do
        let size := (BitVec.slice __opcode 22 2)
        let Zm := (BitVec.slice __opcode 16 5)
        let U := (BitVec.slice __opcode 10 1)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_SMULH_Z_ZZ__ size Zm U Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b011011#6 : (BitVec 6))))) : Bool) : Bool), 1784, (do
        let size :=
          (BitVec.slice __opcode 22 2)
        let Zm := (BitVec.slice __opcode 16 5)
        let U := (BitVec.slice __opcode 10 1)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_UMULH_Z_ZZ__ size Zm U Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x44#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b110000#6 : (BitVec 6))))) : Bool) : Bool), 1785, (do
        let size :=
          (BitVec.slice __opcode 22 2)
        let Zm :=
          (BitVec.slice __opcode 16 5)
        let U :=
          (BitVec.slice __opcode 10 1)
        let Zn :=
          (BitVec.slice __opcode 5 5)
        let Zd :=
          (BitVec.slice __opcode 0 5)
        (decode_SCLAMP_Z_ZZ__ size Zm U Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x44#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b110001#6 : (BitVec 6))))) : Bool) : Bool), 1786, (do
        let size :=
          (BitVec.slice __opcode 22 2)
        let Zm :=
          (BitVec.slice __opcode 16 5)
        let U :=
          (BitVec.slice __opcode 10 1)
        let Zn :=
          (BitVec.slice __opcode 5 5)
        let Zd :=
          (BitVec.slice __opcode 0 5)
        (decode_UCLAMP_Z_ZZ__ size Zm
          U Zn Zd)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 19) (Sail.BitVec.extractLsb __opcode 31 13)) == (0b0000010100101110100#19 : (BitVec 19))) : Bool) : Bool), 1787, (do
        let size :=
          (BitVec.slice __opcode
            22 2)
        let Pg :=
          (BitVec.slice __opcode
            10 3)
        let Zn :=
          (BitVec.slice __opcode 5
            5)
        let Zd :=
          (BitVec.slice __opcode 0
            5)
        (decode_REVD_Z_P_Z__ size
          Pg Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x25#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 15 14)) == (0b01#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 9 9)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1))))))) : Bool) : Bool), 1788, (do
        let i1 :=
          (BitVec.slice
            __opcode 23 1)
        let tszh :=
          (BitVec.slice
            __opcode 22 1)
        let tszl :=
          (BitVec.slice
            __opcode 18 3)
        let Rv :=
          (BitVec.slice
            __opcode 16 2)
        let Pn :=
          (BitVec.slice
            __opcode 10 4)
        let S :=
          (BitVec.slice
            __opcode 9 1)
        let Pm :=
          (BitVec.slice
            __opcode 5 4)
        let Pd :=
          (BitVec.slice
            __opcode 0 4)
        (decode_PSEL_P_PPi__
          i1 tszh tszl Rv Pn S
          Pm Pd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x25#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b010111#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (0#1 : (BitVec 1))))))) : Bool) : Bool), 1789, (do
        let size :=
          (BitVec.slice
            __opcode 22 2)
        let Rm :=
          (BitVec.slice
            __opcode 16 5)
        let U :=
          (BitVec.slice
            __opcode 11 1)
        let lt :=
          (BitVec.slice
            __opcode 10 1)
        let Rn :=
          (BitVec.slice
            __opcode 5 5)
        let Pd :=
          (BitVec.slice
            __opcode 1 3)
        let eq :=
          (BitVec.slice
            __opcode 0 1)
        (decode_WHILELO_PP_RR__
          size Rm U lt Rn
          Pd eq)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x25#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b010111#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (1#1 : (BitVec 1))))))) : Bool) : Bool), 1790, (do
        let size :=
          (BitVec.slice
            __opcode
            22 2)
        let Rm :=
          (BitVec.slice
            __opcode
            16 5)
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
            __opcode 5
            5)
        let Pd :=
          (BitVec.slice
            __opcode 1
            3)
        let eq :=
          (BitVec.slice
            __opcode 0
            1)
        (decode_WHILELS_PP_RR__
          size Rm U lt
          Rn Pd eq)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x25#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b010101#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (0#1 : (BitVec 1))))))) : Bool) : Bool), 1791, (do
        let size :=
          (BitVec.slice
            __opcode
            22 2)
        let Rm :=
          (BitVec.slice
            __opcode
            16 5)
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
        let Pd :=
          (BitVec.slice
            __opcode
            1 3)
        let eq :=
          (BitVec.slice
            __opcode
            0 1)
        (decode_WHILELT_PP_RR__
          size Rm
          U lt Rn
          Pd eq)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x25#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b010101#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (1#1 : (BitVec 1))))))) : Bool) : Bool), 1792, (do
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
        let Pd :=
          (BitVec.slice
            __opcode
            1
            3)
        let eq :=
          (BitVec.slice
            __opcode
            0
            1)
        (decode_WHILELE_PP_RR__
          size
          Rm U
          lt
          Rn
          Pd
          eq)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x25#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b010110#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (1#1 : (BitVec 1))))))) : Bool) : Bool), 1793, (do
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
        let Pd :=
          (BitVec.slice
            __opcode
            1
            3)
        let eq :=
          (BitVec.slice
            __opcode
            0
            1)
        (decode_WHILEHI_PP_RR__
          size
          Rm
          U
          lt
          Rn
          Pd
          eq)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x25#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b010110#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (0#1 : (BitVec 1))))))) : Bool) : Bool), 1794, (do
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
        let Pd :=
          (BitVec.slice
            __opcode
            1
            3)
        let eq :=
          (BitVec.slice
            __opcode
            0
            1)
        (decode_WHILEHS_PP_RR__
          size
          Rm
          U
          lt
          Rn
          Pd
          eq)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x25#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b010100#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (1#1 : (BitVec 1))))))) : Bool) : Bool), 1795, (do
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
        let Pd :=
          (BitVec.slice
            __opcode
            1
            3)
        let eq :=
          (BitVec.slice
            __opcode
            0
            1)
        (decode_WHILEGT_PP_RR__
          size
          Rm
          U
          lt
          Rn
          Pd
          eq)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x25#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b010100#6 : (BitVec 6))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (0#1 : (BitVec 1))))))) : Bool) : Bool), 1796, (do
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
        let Pd :=
          (BitVec.slice
            __opcode
            1
            3)
        let eq :=
          (BitVec.slice
            __opcode
            0
            1)
        (decode_WHILEGE_PP_RR__
          size
          Rm
          U
          lt
          Rn
          Pd
          eq)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0x45B#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001010#6 : (BitVec 6))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 5 5)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 1797, (do
        let tszh :=
          (BitVec.slice
            __opcode
            22
            1)
        let tszl :=
          (BitVec.slice
            __opcode
            20
            1)
        let imm4 :=
          (BitVec.slice
            __opcode
            16
            4)
        let U :=
          (BitVec.slice
            __opcode
            12
            1)
        let R :=
          (BitVec.slice
            __opcode
            11
            1)
        let Zn :=
          (BitVec.slice
            __opcode
            6
            4)
        let Zd :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_SQRSHRN_Z_MZ2__
          tszh
          tszl
          imm4
          U
          R
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0x45B#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000010#6 : (BitVec 6))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 5 5)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 1798, (do
        let tszh :=
          (BitVec.slice
            __opcode
            22
            1)
        let tszl :=
          (BitVec.slice
            __opcode
            20
            1)
        let imm4 :=
          (BitVec.slice
            __opcode
            16
            4)
        let U :=
          (BitVec.slice
            __opcode
            12
            1)
        let R :=
          (BitVec.slice
            __opcode
            11
            1)
        let Zn :=
          (BitVec.slice
            __opcode
            6
            4)
        let Zd :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_SQRSHRUN_Z_MZ2__
          tszh
          tszl
          imm4
          U
          R
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0x45B#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001110#6 : (BitVec 6))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 5 5)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 1799, (do
        let tszh :=
          (BitVec.slice
            __opcode
            22
            1)
        let tszl :=
          (BitVec.slice
            __opcode
            20
            1)
        let imm4 :=
          (BitVec.slice
            __opcode
            16
            4)
        let U :=
          (BitVec.slice
            __opcode
            12
            1)
        let R :=
          (BitVec.slice
            __opcode
            11
            1)
        let Zn :=
          (BitVec.slice
            __opcode
            6
            4)
        let Zd :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_UQRSHRN_Z_MZ2__
          tszh
          tszl
          imm4
          U
          R
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b0100010100110001010000#22 : (BitVec 22))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 5 5)) == (0#1 : (BitVec 1)))) : Bool) : Bool), 1800, (do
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
        let Zn :=
          (BitVec.slice
            __opcode
            6
            4)
        let Zd :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_SQCVTN_Z_MZ2__
          tszh
          tszl
          U
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b0100010100110001010100#22 : (BitVec 22))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 5 5)) == (0#1 : (BitVec 1)))) : Bool) : Bool), 1801, (do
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
        let Zn :=
          (BitVec.slice
            __opcode
            6
            4)
        let Zd :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_SQCVTUN_Z_MZ2__
          tszh
          tszl
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b0100010100110001010010#22 : (BitVec 22))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 5 5)) == (0#1 : (BitVec 1)))) : Bool) : Bool), 1802, (do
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
        let Zn :=
          (BitVec.slice
            __opcode
            6
            4)
        let Zd :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_UQCVTN_Z_MZ2__
          tszh
          tszl
          U
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b00000101001#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001001#6 : (BitVec 6)))) : Bool) : Bool), 1803, (do
        let i1 :=
          (BitVec.slice
            __opcode
            20
            1)
        let tsz :=
          (BitVec.slice
            __opcode
            16
            4)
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
        (decode_DUPQ_Z_Zi__
          i1
          tsz
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0x056#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001001#6 : (BitVec 6)))) : Bool) : Bool), 1804, (do
        let imm4 :=
          (BitVec.slice
            __opcode
            16
            4)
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
        (decode_EXTQ_Z_ZI_Des
          imm4
          Zm
          Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x44#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111110#6 : (BitVec 6))))) : Bool) : Bool), 1805, (do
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
        (decode_TBLQ_Z_ZZ__
          size
          Zm
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x05#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001101#6 : (BitVec 6))))) : Bool) : Bool), 1806, (do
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
        (decode_TBXQ_Z_ZZ__
          size
          Zm
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x44#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111010#6 : (BitVec 6))))) : Bool) : Bool), 1807, (do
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
        (decode_UZPQ1_Z_ZZ__
          size
          Zm
          H
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x44#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111011#6 : (BitVec 6))))) : Bool) : Bool), 1808, (do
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
        (decode_UZPQ2_Z_ZZ__
          size
          Zm
          H
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x44#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111000#6 : (BitVec 6))))) : Bool) : Bool), 1809, (do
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
        (decode_ZIPQ1_Z_ZZ__
          size
          Zm
          H
          Zn
          Zd)
        (pure false))⟩ ]

end
end IsaWitness.Std.Cycle.RegistryV2.Model
