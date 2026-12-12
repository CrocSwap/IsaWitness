/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Site
public import ArmFull.Fn.M1496

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.exception

def sVESeg22Sites (__opcode : BitVec 32) : List (Site Bool) := [
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100101101#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b011#3 : (BitVec 3)))) : Bool) : Bool), 1930, (do
        let dtype := (BitVec.slice __opcode 21 4)
        let Rm := (BitVec.slice __opcode 16 5)
        let Pg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 0 5)
        (decode_LDFF1SB_Z_P_BR_S32 dtype Rm Pg Rn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100101110#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b011#3 : (BitVec 3)))) : Bool) : Bool), 1931, (do
        let dtype := (BitVec.slice __opcode 21 4)
        let Rm := (BitVec.slice __opcode 16 5)
        let Pg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 0 5)
        (decode_LDFF1SB_Z_P_BR_S16 dtype Rm Pg Rn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100101111#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b011#3 : (BitVec 3)))) : Bool) : Bool), 1932, (do
        let dtype := (BitVec.slice __opcode 21 4)
        let Rm := (BitVec.slice __opcode 16 5)
        let Pg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 0 5)
        (decode_LDFF1D_Z_P_BR_U64 dtype Rm Pg Rn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100100000#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b110#3 : (BitVec 3)))) : Bool) : Bool), 1933, (do
        let msz := (BitVec.slice __opcode 23 2)
        let Rm := (BitVec.slice __opcode 16 5)
        let Pg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 0 5)
        (decode_LDNT1B_Z_P_BR_Contiguous msz Rm Pg Rn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100100100#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b110#3 : (BitVec 3)))) : Bool) : Bool), 1934, (do
        let msz := (BitVec.slice __opcode 23 2)
        let Rm := (BitVec.slice __opcode 16 5)
        let Pg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 0 5)
        (decode_LDNT1H_Z_P_BR_Contiguous msz Rm Pg Rn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100101000#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b110#3 : (BitVec 3)))) : Bool) : Bool), 1935, (do
        let msz := (BitVec.slice __opcode 23 2)
        let Rm := (BitVec.slice __opcode 16 5)
        let Pg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 0 5)
        (decode_LDNT1W_Z_P_BR_Contiguous msz Rm Pg Rn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100101100#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b110#3 : (BitVec 3)))) : Bool) : Bool), 1936, (do
        let msz := (BitVec.slice __opcode 23 2)
        let Rm := (BitVec.slice __opcode 16 5)
        let Pg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 0 5)
        (decode_LDNT1D_Z_P_BR_Contiguous msz Rm Pg Rn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100100001#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b110#3 : (BitVec 3)))) : Bool) : Bool), 1937, (do
        let msz := (BitVec.slice __opcode 23 2)
        let Rm := (BitVec.slice __opcode 16 5)
        let Pg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 0 5)
        (decode_LD2B_Z_P_BR_Contiguous msz Rm Pg Rn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100100101#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b110#3 : (BitVec 3)))) : Bool) : Bool), 1938, (do
        let msz := (BitVec.slice __opcode 23 2)
        let Rm := (BitVec.slice __opcode 16 5)
        let Pg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 0 5)
        (decode_LD2H_Z_P_BR_Contiguous msz Rm Pg Rn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100101001#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b110#3 : (BitVec 3)))) : Bool) : Bool), 1939, (do
        let msz := (BitVec.slice __opcode 23 2)
        let Rm := (BitVec.slice __opcode 16 5)
        let Pg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 0 5)
        (decode_LD2W_Z_P_BR_Contiguous msz Rm Pg Rn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100101101#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b110#3 : (BitVec 3)))) : Bool) : Bool), 1940, (do
        let msz := (BitVec.slice __opcode 23 2)
        let Rm := (BitVec.slice __opcode 16 5)
        let Pg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 0 5)
        (decode_LD2D_Z_P_BR_Contiguous msz Rm Pg Rn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100100010#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b110#3 : (BitVec 3)))) : Bool) : Bool), 1941, (do
        let msz := (BitVec.slice __opcode 23 2)
        let Rm := (BitVec.slice __opcode 16 5)
        let Pg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 0 5)
        (decode_LD3B_Z_P_BR_Contiguous msz Rm Pg Rn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100100110#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b110#3 : (BitVec 3)))) : Bool) : Bool), 1942, (do
        let msz := (BitVec.slice __opcode 23 2)
        let Rm := (BitVec.slice __opcode 16 5)
        let Pg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 0 5)
        (decode_LD3H_Z_P_BR_Contiguous msz Rm Pg Rn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100101010#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b110#3 : (BitVec 3)))) : Bool) : Bool), 1943, (do
        let msz := (BitVec.slice __opcode 23 2)
        let Rm := (BitVec.slice __opcode 16 5)
        let Pg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 0 5)
        (decode_LD3W_Z_P_BR_Contiguous msz Rm Pg
          Rn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100101110#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b110#3 : (BitVec 3)))) : Bool) : Bool), 1944, (do
        let msz :=
          (BitVec.slice __opcode 23 2)
        let Rm := (BitVec.slice __opcode 16 5)
        let Pg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 0 5)
        (decode_LD3D_Z_P_BR_Contiguous msz Rm
          Pg Rn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100100011#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b110#3 : (BitVec 3)))) : Bool) : Bool), 1945, (do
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
        (decode_LD4B_Z_P_BR_Contiguous msz
          Rm Pg Rn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100100111#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b110#3 : (BitVec 3)))) : Bool) : Bool), 1946, (do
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
        (decode_LD4H_Z_P_BR_Contiguous
          msz Rm Pg Rn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100101011#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b110#3 : (BitVec 3)))) : Bool) : Bool), 1947, (do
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
        (decode_LD4W_Z_P_BR_Contiguous
          msz Rm Pg Rn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100101111#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b110#3 : (BitVec 3)))) : Bool) : Bool), 1948, (do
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
        (decode_LD4D_Z_P_BR_Contiguous
          msz Rm Pg Rn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100100101#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b100#3 : (BitVec 3)))) : Bool) : Bool), 1949, (do
        let num :=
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
        (decode_LD2Q_Z_P_BR_Contiguous
          num Rm Pg Rn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100101001#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b100#3 : (BitVec 3)))) : Bool) : Bool), 1950, (do
        let num :=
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
        (decode_LD3Q_Z_P_BR_Contiguous
          num Rm Pg Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100101101#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b100#3 : (BitVec 3)))) : Bool) : Bool), 1951, (do
        let num :=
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
        (decode_LD4Q_Z_P_BR_Contiguous
          num Rm
          Pg Rn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100100000#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b000#3 : (BitVec 3)))) : Bool) : Bool), 1952, (do
        let msz :=
          (BitVec.slice
            __opcode
            23
            2)
        let ssz :=
          (BitVec.slice
            __opcode
            21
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
        (decode_LD1RQB_Z_P_BR_Contiguous
          msz
          ssz
          Rm
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100100100#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b000#3 : (BitVec 3)))) : Bool) : Bool), 1953, (do
        let msz :=
          (BitVec.slice
            __opcode
            23
            2)
        let ssz :=
          (BitVec.slice
            __opcode
            21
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
        (decode_LD1RQH_Z_P_BR_Contiguous
          msz
          ssz
          Rm
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100101000#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b000#3 : (BitVec 3)))) : Bool) : Bool), 1954, (do
        let msz :=
          (BitVec.slice
            __opcode
            23
            2)
        let ssz :=
          (BitVec.slice
            __opcode
            21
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
        (decode_LD1RQW_Z_P_BR_Contiguous
          msz
          ssz
          Rm
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100101100#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b000#3 : (BitVec 3)))) : Bool) : Bool), 1955, (do
        let msz :=
          (BitVec.slice
            __opcode
            23
            2)
        let ssz :=
          (BitVec.slice
            __opcode
            21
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
        (decode_LD1RQD_Z_P_BR_Contiguous
          msz
          ssz
          Rm
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100100001#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b000#3 : (BitVec 3)))) : Bool) : Bool), 1956, (do
        let msz :=
          (BitVec.slice
            __opcode
            23
            2)
        let ssz :=
          (BitVec.slice
            __opcode
            21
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
        (decode_LD1ROB_Z_P_BR_Contiguous
          msz
          ssz
          Rm
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100100101#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b000#3 : (BitVec 3)))) : Bool) : Bool), 1957, (do
        let msz :=
          (BitVec.slice
            __opcode
            23
            2)
        let ssz :=
          (BitVec.slice
            __opcode
            21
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
        (decode_LD1ROH_Z_P_BR_Contiguous
          msz
          ssz
          Rm
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100101001#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b000#3 : (BitVec 3)))) : Bool) : Bool), 1958, (do
        let msz :=
          (BitVec.slice
            __opcode
            23
            2)
        let ssz :=
          (BitVec.slice
            __opcode
            21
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
        (decode_LD1ROW_Z_P_BR_Contiguous
          msz
          ssz
          Rm
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100101101#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b000#3 : (BitVec 3)))) : Bool) : Bool), 1959, (do
        let msz :=
          (BitVec.slice
            __opcode
            23
            2)
        let ssz :=
          (BitVec.slice
            __opcode
            21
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
        (decode_LD1ROD_Z_P_BR_Contiguous
          msz
          ssz
          Rm
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA40#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b101#3 : (BitVec 3)))) : Bool) : Bool), 1960, (do
        let dtype :=
          (BitVec.slice
            __opcode
            21
            4)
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
        (decode_LD1B_Z_P_BI_U8
          dtype
          imm4
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA42#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b101#3 : (BitVec 3)))) : Bool) : Bool), 1961, (do
        let dtype :=
          (BitVec.slice
            __opcode
            21
            4)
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
        (decode_LD1B_Z_P_BI_U16
          dtype
          imm4
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA44#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b101#3 : (BitVec 3)))) : Bool) : Bool), 1962, (do
        let dtype :=
          (BitVec.slice
            __opcode
            21
            4)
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
        (decode_LD1B_Z_P_BI_U32
          dtype
          imm4
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA46#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b101#3 : (BitVec 3)))) : Bool) : Bool), 1963, (do
        let dtype :=
          (BitVec.slice
            __opcode
            21
            4)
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
        (decode_LD1B_Z_P_BI_U64
          dtype
          imm4
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA48#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b101#3 : (BitVec 3)))) : Bool) : Bool), 1964, (do
        let dtype :=
          (BitVec.slice
            __opcode
            21
            4)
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
        (decode_LD1SW_Z_P_BI_S64
          dtype
          imm4
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA4A#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b101#3 : (BitVec 3)))) : Bool) : Bool), 1965, (do
        let dtype :=
          (BitVec.slice
            __opcode
            21
            4)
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
        (decode_LD1H_Z_P_BI_U16
          dtype
          imm4
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA4C#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b101#3 : (BitVec 3)))) : Bool) : Bool), 1966, (do
        let dtype :=
          (BitVec.slice
            __opcode
            21
            4)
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
        (decode_LD1H_Z_P_BI_U32
          dtype
          imm4
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA4E#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b101#3 : (BitVec 3)))) : Bool) : Bool), 1967, (do
        let dtype :=
          (BitVec.slice
            __opcode
            21
            4)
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
        (decode_LD1H_Z_P_BI_U64
          dtype
          imm4
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA50#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b101#3 : (BitVec 3)))) : Bool) : Bool), 1968, (do
        let dtype :=
          (BitVec.slice
            __opcode
            21
            4)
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
        (decode_LD1SH_Z_P_BI_S64
          dtype
          imm4
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA52#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b101#3 : (BitVec 3)))) : Bool) : Bool), 1969, (do
        let dtype :=
          (BitVec.slice
            __opcode
            21
            4)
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
        (decode_LD1SH_Z_P_BI_S32
          dtype
          imm4
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA54#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b101#3 : (BitVec 3)))) : Bool) : Bool), 1970, (do
        let dtype :=
          (BitVec.slice
            __opcode
            21
            4)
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
        (decode_LD1W_Z_P_BI_U32
          dtype
          imm4
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA56#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b101#3 : (BitVec 3)))) : Bool) : Bool), 1971, (do
        let dtype :=
          (BitVec.slice
            __opcode
            21
            4)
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
        (decode_LD1W_Z_P_BI_U64
          dtype
          imm4
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA58#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b101#3 : (BitVec 3)))) : Bool) : Bool), 1972, (do
        let dtype :=
          (BitVec.slice
            __opcode
            21
            4)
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
        (decode_LD1SB_Z_P_BI_S64
          dtype
          imm4
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA5A#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b101#3 : (BitVec 3)))) : Bool) : Bool), 1973, (do
        let dtype :=
          (BitVec.slice
            __opcode
            21
            4)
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
        (decode_LD1SB_Z_P_BI_S32
          dtype
          imm4
          Pg
          Rn
          Zt)
        (pure false))⟩ ]

end
end IsaWitness.Std.Cycle.RegistryV2.Model
