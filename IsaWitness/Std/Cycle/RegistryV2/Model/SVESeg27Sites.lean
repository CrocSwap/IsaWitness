/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Site
public import ArmFull.Fn.M1501

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.exception

def sVESeg27Sites (__opcode : BitVec 32) : List (Site Bool) := [
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11100101011#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 13 13)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 2133, (do
        let msz := (BitVec.slice __opcode 23 2)
        let Zm := (BitVec.slice __opcode 16 5)
        let xs := (BitVec.slice __opcode 14 1)
        let Pg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 0 5)
        (decode_ST1W_Z_P_BZ_S_x32_scaled msz Zm xs Pg Rn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11100100000#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b101#3 : (BitVec 3)))) : Bool) : Bool), 2134, (do
        let msz := (BitVec.slice __opcode 23 2)
        let Zm := (BitVec.slice __opcode 16 5)
        let Pg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 0 5)
        (decode_ST1B_Z_P_BZ_D_64_unscaled msz Zm Pg Rn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11100100100#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b101#3 : (BitVec 3)))) : Bool) : Bool), 2135, (do
        let msz := (BitVec.slice __opcode 23 2)
        let Zm := (BitVec.slice __opcode 16 5)
        let Pg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 0 5)
        (decode_ST1H_Z_P_BZ_D_64_unscaled msz Zm Pg Rn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11100101000#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b101#3 : (BitVec 3)))) : Bool) : Bool), 2136, (do
        let msz := (BitVec.slice __opcode 23 2)
        let Zm := (BitVec.slice __opcode 16 5)
        let Pg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 0 5)
        (decode_ST1W_Z_P_BZ_D_64_unscaled msz Zm Pg Rn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11100101100#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b101#3 : (BitVec 3)))) : Bool) : Bool), 2137, (do
        let msz := (BitVec.slice __opcode 23 2)
        let Zm := (BitVec.slice __opcode 16 5)
        let Pg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 0 5)
        (decode_ST1D_Z_P_BZ_D_64_unscaled msz Zm Pg Rn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11100100101#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b101#3 : (BitVec 3)))) : Bool) : Bool), 2138, (do
        let msz := (BitVec.slice __opcode 23 2)
        let Zm := (BitVec.slice __opcode 16 5)
        let Pg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 0 5)
        (decode_ST1H_Z_P_BZ_D_64_scaled msz Zm Pg Rn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11100101001#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b101#3 : (BitVec 3)))) : Bool) : Bool), 2139, (do
        let msz := (BitVec.slice __opcode 23 2)
        let Zm := (BitVec.slice __opcode 16 5)
        let Pg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 0 5)
        (decode_ST1W_Z_P_BZ_D_64_scaled msz Zm Pg Rn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11100101101#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b101#3 : (BitVec 3)))) : Bool) : Bool), 2140, (do
        let msz := (BitVec.slice __opcode 23 2)
        let Zm := (BitVec.slice __opcode 16 5)
        let Pg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 0 5)
        (decode_ST1D_Z_P_BZ_D_64_scaled msz Zm Pg Rn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11100100010#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b101#3 : (BitVec 3)))) : Bool) : Bool), 2141, (do
        let msz := (BitVec.slice __opcode 23 2)
        let imm5 := (BitVec.slice __opcode 16 5)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 0 5)
        (decode_ST1B_Z_P_AI_D msz imm5 Pg Zn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11100100110#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b101#3 : (BitVec 3)))) : Bool) : Bool), 2142, (do
        let msz := (BitVec.slice __opcode 23 2)
        let imm5 := (BitVec.slice __opcode 16 5)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 0 5)
        (decode_ST1H_Z_P_AI_D msz imm5 Pg Zn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11100101010#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b101#3 : (BitVec 3)))) : Bool) : Bool), 2143, (do
        let msz := (BitVec.slice __opcode 23 2)
        let imm5 := (BitVec.slice __opcode 16 5)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 0 5)
        (decode_ST1W_Z_P_AI_D msz imm5 Pg Zn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11100101110#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b101#3 : (BitVec 3)))) : Bool) : Bool), 2144, (do
        let msz := (BitVec.slice __opcode 23 2)
        let imm5 := (BitVec.slice __opcode 16 5)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 0 5)
        (decode_ST1D_Z_P_AI_D msz imm5 Pg Zn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11100100011#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b101#3 : (BitVec 3)))) : Bool) : Bool), 2145, (do
        let msz := (BitVec.slice __opcode 23 2)
        let imm5 := (BitVec.slice __opcode 16 5)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 0 5)
        (decode_ST1B_Z_P_AI_S msz imm5 Pg Zn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11100100111#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b101#3 : (BitVec 3)))) : Bool) : Bool), 2146, (do
        let msz := (BitVec.slice __opcode 23 2)
        let imm5 := (BitVec.slice __opcode 16 5)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 0 5)
        (decode_ST1H_Z_P_AI_S msz imm5 Pg Zn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11100101011#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b101#3 : (BitVec 3)))) : Bool) : Bool), 2147, (do
        let msz :=
          (BitVec.slice __opcode 23 2)
        let imm5 :=
          (BitVec.slice __opcode 16 5)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 0 5)
        (decode_ST1W_Z_P_AI_S msz imm5 Pg Zn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b111001000#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 20 20)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b111#3 : (BitVec 3))))) : Bool) : Bool), 2148, (do
        let msz :=
          (BitVec.slice __opcode 23 2)
        let size :=
          (BitVec.slice __opcode 21 2)
        let imm4 :=
          (BitVec.slice __opcode 16 4)
        let Pg :=
          (BitVec.slice __opcode 10 3)
        let Rn :=
          (BitVec.slice __opcode 5 5)
        let Zt :=
          (BitVec.slice __opcode 0 5)
        (decode_ST1B_Z_P_BI__ msz size
          imm4 Pg Rn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b111001001#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 20 20)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b111#3 : (BitVec 3))))) : Bool) : Bool), 2149, (do
        let msz :=
          (BitVec.slice __opcode 23 2)
        let size :=
          (BitVec.slice __opcode 21 2)
        let imm4 :=
          (BitVec.slice __opcode 16 4)
        let Pg :=
          (BitVec.slice __opcode 10 3)
        let Rn :=
          (BitVec.slice __opcode 5 5)
        let Zt :=
          (BitVec.slice __opcode 0 5)
        (decode_ST1H_Z_P_BI__ msz size
          imm4 Pg Rn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 10) (Sail.BitVec.extractLsb __opcode 31 22)) == (0b1110010101#10 : (BitVec 10))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 20 20)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b111#3 : (BitVec 3))))) : Bool) : Bool), 2150, (do
        let msz :=
          (BitVec.slice __opcode
            23 2)
        let sz :=
          (BitVec.slice __opcode
            21 1)
        let imm4 :=
          (BitVec.slice __opcode
            16 4)
        let Pg :=
          (BitVec.slice __opcode
            10 3)
        let Rn :=
          (BitVec.slice __opcode 5
            5)
        let Zt :=
          (BitVec.slice __opcode 0
            5)
        (decode_ST1W_Z_P_BI__ msz
          sz imm4 Pg Rn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xE5E#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b111#3 : (BitVec 3)))) : Bool) : Bool), 2151, (do
        let msz :=
          (BitVec.slice
            __opcode 23 2)
        let imm4 :=
          (BitVec.slice
            __opcode 16 4)
        let Pg :=
          (BitVec.slice
            __opcode 10 3)
        let Rn :=
          (BitVec.slice
            __opcode 5 5)
        let Zt :=
          (BitVec.slice
            __opcode 0 5)
        (decode_ST1D_Z_P_BI__
          msz imm4 Pg Rn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xE50#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b111#3 : (BitVec 3)))) : Bool) : Bool), 2152, (do
        let msz :=
          (BitVec.slice
            __opcode 23 2)
        let imm4 :=
          (BitVec.slice
            __opcode 16 4)
        let Pg :=
          (BitVec.slice
            __opcode 10 3)
        let Rn :=
          (BitVec.slice
            __opcode 5 5)
        let Zt :=
          (BitVec.slice
            __opcode 0 5)
        (decode_ST1W_Z_P_BI_U128
          msz imm4 Pg Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xE5C#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b111#3 : (BitVec 3)))) : Bool) : Bool), 2153, (do
        let msz :=
          (BitVec.slice
            __opcode
            23 2)
        let imm4 :=
          (BitVec.slice
            __opcode
            16 4)
        let Pg :=
          (BitVec.slice
            __opcode
            10 3)
        let Rn :=
          (BitVec.slice
            __opcode 5
            5)
        let Zt :=
          (BitVec.slice
            __opcode 0
            5)
        (decode_ST1D_Z_P_BI_U128
          msz imm4 Pg
          Rn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xE41#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b111#3 : (BitVec 3)))) : Bool) : Bool), 2154, (do
        let msz :=
          (BitVec.slice
            __opcode
            23 2)
        let imm4 :=
          (BitVec.slice
            __opcode
            16 4)
        let Pg :=
          (BitVec.slice
            __opcode
            10 3)
        let Rn :=
          (BitVec.slice
            __opcode
            5 5)
        let Zt :=
          (BitVec.slice
            __opcode
            0 5)
        (decode_STNT1B_Z_P_BI_Contiguous
          msz imm4
          Pg Rn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xE49#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b111#3 : (BitVec 3)))) : Bool) : Bool), 2155, (do
        let msz :=
          (BitVec.slice
            __opcode
            23
            2)
        let imm4 :=
          (BitVec.slice
            __opcode
            16
            4)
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
        (decode_STNT1H_Z_P_BI_Contiguous
          msz
          imm4
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xE51#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b111#3 : (BitVec 3)))) : Bool) : Bool), 2156, (do
        let msz :=
          (BitVec.slice
            __opcode
            23
            2)
        let imm4 :=
          (BitVec.slice
            __opcode
            16
            4)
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
        (decode_STNT1W_Z_P_BI_Contiguous
          msz
          imm4
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xE59#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b111#3 : (BitVec 3)))) : Bool) : Bool), 2157, (do
        let msz :=
          (BitVec.slice
            __opcode
            23
            2)
        let imm4 :=
          (BitVec.slice
            __opcode
            16
            4)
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
        (decode_STNT1D_Z_P_BI_Contiguous
          msz
          imm4
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xE43#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b111#3 : (BitVec 3)))) : Bool) : Bool), 2158, (do
        let msz :=
          (BitVec.slice
            __opcode
            23
            2)
        let imm4 :=
          (BitVec.slice
            __opcode
            16
            4)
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
        (decode_ST2B_Z_P_BI_Contiguous
          msz
          imm4
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xE4B#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b111#3 : (BitVec 3)))) : Bool) : Bool), 2159, (do
        let msz :=
          (BitVec.slice
            __opcode
            23
            2)
        let imm4 :=
          (BitVec.slice
            __opcode
            16
            4)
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
        (decode_ST2H_Z_P_BI_Contiguous
          msz
          imm4
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xE53#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b111#3 : (BitVec 3)))) : Bool) : Bool), 2160, (do
        let msz :=
          (BitVec.slice
            __opcode
            23
            2)
        let imm4 :=
          (BitVec.slice
            __opcode
            16
            4)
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
        (decode_ST2W_Z_P_BI_Contiguous
          msz
          imm4
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xE5B#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b111#3 : (BitVec 3)))) : Bool) : Bool), 2161, (do
        let msz :=
          (BitVec.slice
            __opcode
            23
            2)
        let imm4 :=
          (BitVec.slice
            __opcode
            16
            4)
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
        (decode_ST2D_Z_P_BI_Contiguous
          msz
          imm4
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xE45#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b111#3 : (BitVec 3)))) : Bool) : Bool), 2162, (do
        let msz :=
          (BitVec.slice
            __opcode
            23
            2)
        let imm4 :=
          (BitVec.slice
            __opcode
            16
            4)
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
        (decode_ST3B_Z_P_BI_Contiguous
          msz
          imm4
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xE4D#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b111#3 : (BitVec 3)))) : Bool) : Bool), 2163, (do
        let msz :=
          (BitVec.slice
            __opcode
            23
            2)
        let imm4 :=
          (BitVec.slice
            __opcode
            16
            4)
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
        (decode_ST3H_Z_P_BI_Contiguous
          msz
          imm4
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xE55#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b111#3 : (BitVec 3)))) : Bool) : Bool), 2164, (do
        let msz :=
          (BitVec.slice
            __opcode
            23
            2)
        let imm4 :=
          (BitVec.slice
            __opcode
            16
            4)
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
        (decode_ST3W_Z_P_BI_Contiguous
          msz
          imm4
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xE5D#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b111#3 : (BitVec 3)))) : Bool) : Bool), 2165, (do
        let msz :=
          (BitVec.slice
            __opcode
            23
            2)
        let imm4 :=
          (BitVec.slice
            __opcode
            16
            4)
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
        (decode_ST3D_Z_P_BI_Contiguous
          msz
          imm4
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xE47#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b111#3 : (BitVec 3)))) : Bool) : Bool), 2166, (do
        let msz :=
          (BitVec.slice
            __opcode
            23
            2)
        let imm4 :=
          (BitVec.slice
            __opcode
            16
            4)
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
        (decode_ST4B_Z_P_BI_Contiguous
          msz
          imm4
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xE4F#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b111#3 : (BitVec 3)))) : Bool) : Bool), 2167, (do
        let msz :=
          (BitVec.slice
            __opcode
            23
            2)
        let imm4 :=
          (BitVec.slice
            __opcode
            16
            4)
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
        (decode_ST4H_Z_P_BI_Contiguous
          msz
          imm4
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xE57#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b111#3 : (BitVec 3)))) : Bool) : Bool), 2168, (do
        let msz :=
          (BitVec.slice
            __opcode
            23
            2)
        let imm4 :=
          (BitVec.slice
            __opcode
            16
            4)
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
        (decode_ST4W_Z_P_BI_Contiguous
          msz
          imm4
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xE5F#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b111#3 : (BitVec 3)))) : Bool) : Bool), 2169, (do
        let msz :=
          (BitVec.slice
            __opcode
            23
            2)
        let imm4 :=
          (BitVec.slice
            __opcode
            16
            4)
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
        (decode_ST4D_Z_P_BI_Contiguous
          msz
          imm4
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xE44#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b000#3 : (BitVec 3)))) : Bool) : Bool), 2170, (do
        let num :=
          (BitVec.slice
            __opcode
            22
            2)
        let imm4 :=
          (BitVec.slice
            __opcode
            16
            4)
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
        (decode_ST2Q_Z_P_BI_Contiguous
          num
          imm4
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xE48#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b000#3 : (BitVec 3)))) : Bool) : Bool), 2171, (do
        let num :=
          (BitVec.slice
            __opcode
            22
            2)
        let imm4 :=
          (BitVec.slice
            __opcode
            16
            4)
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
        (decode_ST3Q_Z_P_BI_Contiguous
          num
          imm4
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xE4C#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b000#3 : (BitVec 3)))) : Bool) : Bool), 2172, (do
        let num :=
          (BitVec.slice
            __opcode
            22
            2)
        let imm4 :=
          (BitVec.slice
            __opcode
            16
            4)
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
        (decode_ST4Q_Z_P_BI_Contiguous
          num
          imm4
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10000100000#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b101#3 : (BitVec 3)))) : Bool) : Bool), 2173, (do
        let msz :=
          (BitVec.slice
            __opcode
            23
            2)
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
        let U :=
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
        let Zt :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_LDNT1B_Z_P_AR_S_x32_unscaled
          msz
          Rm
          U
          Pg
          Zn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10000100100#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b101#3 : (BitVec 3)))) : Bool) : Bool), 2174, (do
        let msz :=
          (BitVec.slice
            __opcode
            23
            2)
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
        let U :=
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
        let Zt :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_LDNT1H_Z_P_AR_S_x32_unscaled
          msz
          Rm
          U
          Pg
          Zn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10000101000#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b101#3 : (BitVec 3)))) : Bool) : Bool), 2175, (do
        let msz :=
          (BitVec.slice
            __opcode
            23
            2)
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
        let U :=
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
        let Zt :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_LDNT1W_Z_P_AR_S_x32_unscaled
          msz
          Rm
          U
          Pg
          Zn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10000100000#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b100#3 : (BitVec 3)))) : Bool) : Bool), 2176, (do
        let msz :=
          (BitVec.slice
            __opcode
            23
            2)
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
        let U :=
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
        let Zt :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_LDNT1SB_Z_P_AR_S_x32_unscaled
          msz
          Rm
          U
          Pg
          Zn
          Zt)
        (pure false))⟩ ]

end
end IsaWitness.Std.Cycle.RegistryV2.Model
