/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Site
public import ArmFull.Fn.M1500

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.exception

def sVESeg26Sites (__opcode : BitVec 32) : List (Site Bool) := [
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11000101011#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b100#3 : (BitVec 3)))) : Bool) : Bool), 2090, (do
        let Zm := (BitVec.slice __opcode 16 5)
        let U := (BitVec.slice __opcode 14 1)
        let ff := (BitVec.slice __opcode 13 1)
        let Pg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 0 5)
        (decode_LD1SW_Z_P_BZ_D_64_scaled Zm U ff Pg Rn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11000101011#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b111#3 : (BitVec 3)))) : Bool) : Bool), 2091, (do
        let Zm := (BitVec.slice __opcode 16 5)
        let U := (BitVec.slice __opcode 14 1)
        let ff := (BitVec.slice __opcode 13 1)
        let Pg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 0 5)
        (decode_LDFF1W_Z_P_BZ_D_64_scaled Zm U ff Pg Rn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11000101011#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b101#3 : (BitVec 3)))) : Bool) : Bool), 2092, (do
        let Zm := (BitVec.slice __opcode 16 5)
        let U := (BitVec.slice __opcode 14 1)
        let ff := (BitVec.slice __opcode 13 1)
        let Pg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 0 5)
        (decode_LDFF1SW_Z_P_BZ_D_64_scaled Zm U ff Pg Rn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11000101111#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b110#3 : (BitVec 3)))) : Bool) : Bool), 2093, (do
        let Zm := (BitVec.slice __opcode 16 5)
        let U := (BitVec.slice __opcode 14 1)
        let ff := (BitVec.slice __opcode 13 1)
        let Pg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 0 5)
        (decode_LD1D_Z_P_BZ_D_64_scaled Zm U ff Pg Rn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11000101111#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b111#3 : (BitVec 3)))) : Bool) : Bool), 2094, (do
        let Zm := (BitVec.slice __opcode 16 5)
        let U := (BitVec.slice __opcode 14 1)
        let ff := (BitVec.slice __opcode 13 1)
        let Pg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 0 5)
        (decode_LDFF1D_Z_P_BZ_D_64_scaled Zm U ff Pg Rn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b111001000#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b010#3 : (BitVec 3)))) : Bool) : Bool), 2095, (do
        let size := (BitVec.slice __opcode 21 2)
        let Rm := (BitVec.slice __opcode 16 5)
        let Pg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 0 5)
        (decode_ST1B_Z_P_BR__ size Rm Pg Rn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b111001001#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b010#3 : (BitVec 3)))) : Bool) : Bool), 2096, (do
        let size := (BitVec.slice __opcode 21 2)
        let Rm := (BitVec.slice __opcode 16 5)
        let Pg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 0 5)
        (decode_ST1H_Z_P_BR__ size Rm Pg Rn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 10) (Sail.BitVec.extractLsb __opcode 31 22)) == (0b1110010101#10 : (BitVec 10))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b010#3 : (BitVec 3)))) : Bool) : Bool), 2097, (do
        let sz := (BitVec.slice __opcode 21 1)
        let Rm := (BitVec.slice __opcode 16 5)
        let Pg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 0 5)
        (decode_ST1W_Z_P_BR__ sz Rm Pg Rn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11100101111#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b010#3 : (BitVec 3)))) : Bool) : Bool), 2098, (do
        let Rm := (BitVec.slice __opcode 16 5)
        let Pg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 0 5)
        (decode_ST1D_Z_P_BR__ Rm Pg Rn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11100101000#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b010#3 : (BitVec 3)))) : Bool) : Bool), 2099, (do
        let Rm := (BitVec.slice __opcode 16 5)
        let Pg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 0 5)
        (decode_ST1W_Z_P_BR_U128 Rm Pg Rn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11100101110#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b010#3 : (BitVec 3)))) : Bool) : Bool), 2100, (do
        let Rm := (BitVec.slice __opcode 16 5)
        let Pg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 0 5)
        (decode_ST1D_Z_P_BR_U128 Rm Pg Rn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 10) (Sail.BitVec.extractLsb __opcode 31 22)) == (0b1110010110#10 : (BitVec 10))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b000#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 2101, (do
        let imm9h := (BitVec.slice __opcode 16 6)
        let imm9l := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Pt := (BitVec.slice __opcode 0 4)
        (decode_STR_P_BI__ imm9h imm9l Rn Pt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 10) (Sail.BitVec.extractLsb __opcode 31 22)) == (0b1110010110#10 : (BitVec 10))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b010#3 : (BitVec 3)))) : Bool) : Bool), 2102, (do
        let imm9h := (BitVec.slice __opcode 16 6)
        let imm9l := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 0 5)
        (decode_STR_Z_BI__ imm9h imm9l Rn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11100100000#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b011#3 : (BitVec 3)))) : Bool) : Bool), 2103, (do
        let msz := (BitVec.slice __opcode 23 2)
        let Rm := (BitVec.slice __opcode 16 5)
        let Pg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 0 5)
        (decode_STNT1B_Z_P_BR_Contiguous msz Rm Pg
          Rn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11100100100#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b011#3 : (BitVec 3)))) : Bool) : Bool), 2104, (do
        let msz :=
          (BitVec.slice __opcode 23 2)
        let Rm := (BitVec.slice __opcode 16 5)
        let Pg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 0 5)
        (decode_STNT1H_Z_P_BR_Contiguous msz
          Rm Pg Rn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11100101000#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b011#3 : (BitVec 3)))) : Bool) : Bool), 2105, (do
        let msz :=
          (BitVec.slice __opcode 23 2)
        let Rm :=
          (BitVec.slice __opcode 16 5)
        let Pg :=
          (BitVec.slice __opcode 10 3)
        let Rn :=
          (BitVec.slice __opcode 5 5)
        let Zt :=
          (BitVec.slice __opcode 0 5)
        (decode_STNT1W_Z_P_BR_Contiguous
          msz Rm Pg Rn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11100101100#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b011#3 : (BitVec 3)))) : Bool) : Bool), 2106, (do
        let msz :=
          (BitVec.slice __opcode 23 2)
        let Rm :=
          (BitVec.slice __opcode 16 5)
        let Pg :=
          (BitVec.slice __opcode 10 3)
        let Rn :=
          (BitVec.slice __opcode 5 5)
        let Zt :=
          (BitVec.slice __opcode 0 5)
        (decode_STNT1D_Z_P_BR_Contiguous
          msz Rm Pg Rn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11100100001#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b011#3 : (BitVec 3)))) : Bool) : Bool), 2107, (do
        let msz :=
          (BitVec.slice __opcode
            23 2)
        let Rm :=
          (BitVec.slice __opcode
            16 5)
        let Pg :=
          (BitVec.slice __opcode
            10 3)
        let Rn :=
          (BitVec.slice __opcode 5
            5)
        let Zt :=
          (BitVec.slice __opcode 0
            5)
        (decode_ST2B_Z_P_BR_Contiguous
          msz Rm Pg Rn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11100100101#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b011#3 : (BitVec 3)))) : Bool) : Bool), 2108, (do
        let msz :=
          (BitVec.slice
            __opcode 23 2)
        let Rm :=
          (BitVec.slice
            __opcode 16 5)
        let Pg :=
          (BitVec.slice
            __opcode 10 3)
        let Rn :=
          (BitVec.slice
            __opcode 5 5)
        let Zt :=
          (BitVec.slice
            __opcode 0 5)
        (decode_ST2H_Z_P_BR_Contiguous
          msz Rm Pg Rn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11100101001#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b011#3 : (BitVec 3)))) : Bool) : Bool), 2109, (do
        let msz :=
          (BitVec.slice
            __opcode 23 2)
        let Rm :=
          (BitVec.slice
            __opcode 16 5)
        let Pg :=
          (BitVec.slice
            __opcode 10 3)
        let Rn :=
          (BitVec.slice
            __opcode 5 5)
        let Zt :=
          (BitVec.slice
            __opcode 0 5)
        (decode_ST2W_Z_P_BR_Contiguous
          msz Rm Pg Rn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11100101101#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b011#3 : (BitVec 3)))) : Bool) : Bool), 2110, (do
        let msz :=
          (BitVec.slice
            __opcode
            23 2)
        let Rm :=
          (BitVec.slice
            __opcode
            16 5)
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
        (decode_ST2D_Z_P_BR_Contiguous
          msz Rm Pg Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11100100010#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b011#3 : (BitVec 3)))) : Bool) : Bool), 2111, (do
        let msz :=
          (BitVec.slice
            __opcode
            23 2)
        let Rm :=
          (BitVec.slice
            __opcode
            16 5)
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
        (decode_ST3B_Z_P_BR_Contiguous
          msz Rm
          Pg Rn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11100100110#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b011#3 : (BitVec 3)))) : Bool) : Bool), 2112, (do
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
        (decode_ST3H_Z_P_BR_Contiguous
          msz
          Rm
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11100101010#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b011#3 : (BitVec 3)))) : Bool) : Bool), 2113, (do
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
        (decode_ST3W_Z_P_BR_Contiguous
          msz
          Rm
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11100101110#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b011#3 : (BitVec 3)))) : Bool) : Bool), 2114, (do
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
        (decode_ST3D_Z_P_BR_Contiguous
          msz
          Rm
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11100100011#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b011#3 : (BitVec 3)))) : Bool) : Bool), 2115, (do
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
        (decode_ST4B_Z_P_BR_Contiguous
          msz
          Rm
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11100100111#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b011#3 : (BitVec 3)))) : Bool) : Bool), 2116, (do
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
        (decode_ST4H_Z_P_BR_Contiguous
          msz
          Rm
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11100101011#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b011#3 : (BitVec 3)))) : Bool) : Bool), 2117, (do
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
        (decode_ST4W_Z_P_BR_Contiguous
          msz
          Rm
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11100101111#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b011#3 : (BitVec 3)))) : Bool) : Bool), 2118, (do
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
        (decode_ST4D_Z_P_BR_Contiguous
          msz
          Rm
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11100100011#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b000#3 : (BitVec 3)))) : Bool) : Bool), 2119, (do
        let num :=
          (BitVec.slice
            __opcode
            22
            2)
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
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
        (decode_ST2Q_Z_P_BR_Contiguous
          num
          Rm
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11100100101#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b000#3 : (BitVec 3)))) : Bool) : Bool), 2120, (do
        let num :=
          (BitVec.slice
            __opcode
            22
            2)
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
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
        (decode_ST3Q_Z_P_BR_Contiguous
          num
          Rm
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11100100111#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b000#3 : (BitVec 3)))) : Bool) : Bool), 2121, (do
        let num :=
          (BitVec.slice
            __opcode
            22
            2)
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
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
        (decode_ST4Q_Z_P_BR_Contiguous
          num
          Rm
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11100100000#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 13 13)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 2122, (do
        let msz :=
          (BitVec.slice
            __opcode
            23
            2)
        let Zm :=
          (BitVec.slice
            __opcode
            16
            5)
        let xs :=
          (BitVec.slice
            __opcode
            14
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
        (decode_ST1B_Z_P_BZ_D_x32_unscaled
          msz
          Zm
          xs
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11100100100#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 13 13)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 2123, (do
        let msz :=
          (BitVec.slice
            __opcode
            23
            2)
        let Zm :=
          (BitVec.slice
            __opcode
            16
            5)
        let xs :=
          (BitVec.slice
            __opcode
            14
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
        (decode_ST1H_Z_P_BZ_D_x32_unscaled
          msz
          Zm
          xs
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11100101000#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 13 13)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 2124, (do
        let msz :=
          (BitVec.slice
            __opcode
            23
            2)
        let Zm :=
          (BitVec.slice
            __opcode
            16
            5)
        let xs :=
          (BitVec.slice
            __opcode
            14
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
        (decode_ST1W_Z_P_BZ_D_x32_unscaled
          msz
          Zm
          xs
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11100101100#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 13 13)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 2125, (do
        let msz :=
          (BitVec.slice
            __opcode
            23
            2)
        let Zm :=
          (BitVec.slice
            __opcode
            16
            5)
        let xs :=
          (BitVec.slice
            __opcode
            14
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
        (decode_ST1D_Z_P_BZ_D_x32_unscaled
          msz
          Zm
          xs
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11100100010#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 13 13)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 2126, (do
        let msz :=
          (BitVec.slice
            __opcode
            23
            2)
        let Zm :=
          (BitVec.slice
            __opcode
            16
            5)
        let xs :=
          (BitVec.slice
            __opcode
            14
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
        (decode_ST1B_Z_P_BZ_S_x32_unscaled
          msz
          Zm
          xs
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11100100110#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 13 13)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 2127, (do
        let msz :=
          (BitVec.slice
            __opcode
            23
            2)
        let Zm :=
          (BitVec.slice
            __opcode
            16
            5)
        let xs :=
          (BitVec.slice
            __opcode
            14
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
        (decode_ST1H_Z_P_BZ_S_x32_unscaled
          msz
          Zm
          xs
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11100101010#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 13 13)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 2128, (do
        let msz :=
          (BitVec.slice
            __opcode
            23
            2)
        let Zm :=
          (BitVec.slice
            __opcode
            16
            5)
        let xs :=
          (BitVec.slice
            __opcode
            14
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
        (decode_ST1W_Z_P_BZ_S_x32_unscaled
          msz
          Zm
          xs
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11100100101#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 13 13)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 2129, (do
        let msz :=
          (BitVec.slice
            __opcode
            23
            2)
        let Zm :=
          (BitVec.slice
            __opcode
            16
            5)
        let xs :=
          (BitVec.slice
            __opcode
            14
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
        (decode_ST1H_Z_P_BZ_D_x32_scaled
          msz
          Zm
          xs
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11100101001#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 13 13)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 2130, (do
        let msz :=
          (BitVec.slice
            __opcode
            23
            2)
        let Zm :=
          (BitVec.slice
            __opcode
            16
            5)
        let xs :=
          (BitVec.slice
            __opcode
            14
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
        (decode_ST1W_Z_P_BZ_D_x32_scaled
          msz
          Zm
          xs
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11100101101#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 13 13)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 2131, (do
        let msz :=
          (BitVec.slice
            __opcode
            23
            2)
        let Zm :=
          (BitVec.slice
            __opcode
            16
            5)
        let xs :=
          (BitVec.slice
            __opcode
            14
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
        (decode_ST1D_Z_P_BZ_D_x32_scaled
          msz
          Zm
          xs
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11100100111#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 13 13)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 2132, (do
        let msz :=
          (BitVec.slice
            __opcode
            23
            2)
        let Zm :=
          (BitVec.slice
            __opcode
            16
            5)
        let xs :=
          (BitVec.slice
            __opcode
            14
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
        (decode_ST1H_Z_P_BZ_S_x32_scaled
          msz
          Zm
          xs
          Pg
          Rn
          Zt)
        (pure false))⟩ ]

end
end IsaWitness.Std.Cycle.RegistryV2.Model
