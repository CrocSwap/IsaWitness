/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Site
public import ArmFull.Fn.M1486

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.exception

def sMESeg0Sites (__opcode : BitVec 32) : List (Site Bool) := [
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100000000#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b000#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 2194, (do
        let Rm := (BitVec.slice __opcode 16 5)
        let msz := (BitVec.slice __opcode 13 2)
        let PNg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 1 4)
        let N := (BitVec.slice __opcode 0 1)
        (decode_LD1B_MZ_P_BR_2 Rm msz PNg Rn Zt N)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100000000#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b001#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 2195, (do
        let Rm := (BitVec.slice __opcode 16 5)
        let msz := (BitVec.slice __opcode 13 2)
        let PNg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 1 4)
        let N := (BitVec.slice __opcode 0 1)
        (decode_LD1H_MZ_P_BR_2 Rm msz PNg Rn Zt N)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100000000#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b010#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 2196, (do
        let Rm := (BitVec.slice __opcode 16 5)
        let msz := (BitVec.slice __opcode 13 2)
        let PNg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 1 4)
        let N := (BitVec.slice __opcode 0 1)
        (decode_LD1W_MZ_P_BR_2 Rm msz PNg Rn Zt N)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100000000#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b011#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 2197, (do
        let Rm := (BitVec.slice __opcode 16 5)
        let msz := (BitVec.slice __opcode 13 2)
        let PNg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 1 4)
        let N := (BitVec.slice __opcode 0 1)
        (decode_LD1D_MZ_P_BR_2 Rm msz PNg Rn Zt N)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100000000#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b100#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b00#2 : (BitVec 2))))) : Bool) : Bool), 2198, (do
        let Rm := (BitVec.slice __opcode 16 5)
        let msz := (BitVec.slice __opcode 13 2)
        let PNg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 2 3)
        let N := (BitVec.slice __opcode 0 1)
        (decode_LD1B_MZ_P_BR_4 Rm msz PNg Rn Zt N)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100000000#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b101#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b00#2 : (BitVec 2))))) : Bool) : Bool), 2199, (do
        let Rm := (BitVec.slice __opcode 16 5)
        let msz := (BitVec.slice __opcode 13 2)
        let PNg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 2 3)
        let N := (BitVec.slice __opcode 0 1)
        (decode_LD1H_MZ_P_BR_4 Rm msz PNg Rn Zt N)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100000000#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b110#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b00#2 : (BitVec 2))))) : Bool) : Bool), 2200, (do
        let Rm := (BitVec.slice __opcode 16 5)
        let msz := (BitVec.slice __opcode 13 2)
        let PNg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 2 3)
        let N := (BitVec.slice __opcode 0 1)
        (decode_LD1W_MZ_P_BR_4 Rm msz PNg Rn Zt N)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100000000#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b111#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b00#2 : (BitVec 2))))) : Bool) : Bool), 2201, (do
        let Rm := (BitVec.slice __opcode 16 5)
        let msz := (BitVec.slice __opcode 13 2)
        let PNg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 2 3)
        let N := (BitVec.slice __opcode 0 1)
        (decode_LD1D_MZ_P_BR_4 Rm msz PNg Rn Zt N)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100000000#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b000#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (1#1 : (BitVec 1))))) : Bool) : Bool), 2202, (do
        let Rm := (BitVec.slice __opcode 16 5)
        let msz := (BitVec.slice __opcode 13 2)
        let PNg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 1 4)
        let N := (BitVec.slice __opcode 0 1)
        (decode_LDNT1B_MZ_P_BR_2 Rm msz PNg Rn Zt N)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100000000#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b001#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (1#1 : (BitVec 1))))) : Bool) : Bool), 2203, (do
        let Rm := (BitVec.slice __opcode 16 5)
        let msz := (BitVec.slice __opcode 13 2)
        let PNg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 1 4)
        let N := (BitVec.slice __opcode 0 1)
        (decode_LDNT1H_MZ_P_BR_2 Rm msz PNg Rn Zt N)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100000000#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b010#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (1#1 : (BitVec 1))))) : Bool) : Bool), 2204, (do
        let Rm := (BitVec.slice __opcode 16 5)
        let msz := (BitVec.slice __opcode 13 2)
        let PNg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 1 4)
        let N := (BitVec.slice __opcode 0 1)
        (decode_LDNT1W_MZ_P_BR_2 Rm msz PNg Rn Zt N)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100000000#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b011#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (1#1 : (BitVec 1))))) : Bool) : Bool), 2205, (do
        let Rm := (BitVec.slice __opcode 16 5)
        let msz := (BitVec.slice __opcode 13 2)
        let PNg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 1 4)
        let N := (BitVec.slice __opcode 0 1)
        (decode_LDNT1D_MZ_P_BR_2 Rm msz PNg Rn Zt N)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100000000#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b100#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b01#2 : (BitVec 2))))) : Bool) : Bool), 2206, (do
        let Rm := (BitVec.slice __opcode 16 5)
        let msz := (BitVec.slice __opcode 13 2)
        let PNg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 2 3)
        let N := (BitVec.slice __opcode 0 1)
        (decode_LDNT1B_MZ_P_BR_4 Rm msz PNg Rn Zt N)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100000000#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b101#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b01#2 : (BitVec 2))))) : Bool) : Bool), 2207, (do
        let Rm := (BitVec.slice __opcode 16 5)
        let msz := (BitVec.slice __opcode 13 2)
        let PNg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 2 3)
        let N := (BitVec.slice __opcode 0 1)
        (decode_LDNT1H_MZ_P_BR_4 Rm msz PNg Rn Zt
          N)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100000000#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b110#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b01#2 : (BitVec 2))))) : Bool) : Bool), 2208, (do
        let Rm := (BitVec.slice __opcode 16 5)
        let msz :=
          (BitVec.slice __opcode 13 2)
        let PNg :=
          (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 2 3)
        let N := (BitVec.slice __opcode 0 1)
        (decode_LDNT1W_MZ_P_BR_4 Rm msz PNg Rn
          Zt N)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100000000#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b111#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b01#2 : (BitVec 2))))) : Bool) : Bool), 2209, (do
        let Rm :=
          (BitVec.slice __opcode 16 5)
        let msz :=
          (BitVec.slice __opcode 13 2)
        let PNg :=
          (BitVec.slice __opcode 10 3)
        let Rn :=
          (BitVec.slice __opcode 5 5)
        let Zt :=
          (BitVec.slice __opcode 2 3)
        let N :=
          (BitVec.slice __opcode 0 1)
        (decode_LDNT1D_MZ_P_BR_4 Rm msz
          PNg Rn Zt N)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100000001#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b000#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 2210, (do
        let Rm :=
          (BitVec.slice __opcode 16 5)
        let msz :=
          (BitVec.slice __opcode 13 2)
        let PNg :=
          (BitVec.slice __opcode 10 3)
        let Rn :=
          (BitVec.slice __opcode 5 5)
        let Zt :=
          (BitVec.slice __opcode 1 4)
        let N :=
          (BitVec.slice __opcode 0 1)
        (decode_ST1B_MZ_P_BR_2 Rm msz
          PNg Rn Zt N)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100000001#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b001#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 2211, (do
        let Rm :=
          (BitVec.slice __opcode
            16 5)
        let msz :=
          (BitVec.slice __opcode
            13 2)
        let PNg :=
          (BitVec.slice __opcode
            10 3)
        let Rn :=
          (BitVec.slice __opcode 5
            5)
        let Zt :=
          (BitVec.slice __opcode 1
            4)
        let N :=
          (BitVec.slice __opcode 0
            1)
        (decode_ST1H_MZ_P_BR_2 Rm
          msz PNg Rn Zt N)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100000001#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b010#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 2212, (do
        let Rm :=
          (BitVec.slice
            __opcode 16 5)
        let msz :=
          (BitVec.slice
            __opcode 13 2)
        let PNg :=
          (BitVec.slice
            __opcode 10 3)
        let Rn :=
          (BitVec.slice
            __opcode 5 5)
        let Zt :=
          (BitVec.slice
            __opcode 1 4)
        let N :=
          (BitVec.slice
            __opcode 0 1)
        (decode_ST1W_MZ_P_BR_2
          Rm msz PNg Rn Zt N)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100000001#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b011#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 2213, (do
        let Rm :=
          (BitVec.slice
            __opcode 16 5)
        let msz :=
          (BitVec.slice
            __opcode 13 2)
        let PNg :=
          (BitVec.slice
            __opcode 10 3)
        let Rn :=
          (BitVec.slice
            __opcode 5 5)
        let Zt :=
          (BitVec.slice
            __opcode 1 4)
        let N :=
          (BitVec.slice
            __opcode 0 1)
        (decode_ST1D_MZ_P_BR_2
          Rm msz PNg Rn Zt
          N)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100000001#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b100#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b00#2 : (BitVec 2))))) : Bool) : Bool), 2214, (do
        let Rm :=
          (BitVec.slice
            __opcode
            16 5)
        let msz :=
          (BitVec.slice
            __opcode
            13 2)
        let PNg :=
          (BitVec.slice
            __opcode
            10 3)
        let Rn :=
          (BitVec.slice
            __opcode 5
            5)
        let Zt :=
          (BitVec.slice
            __opcode 2
            3)
        let N :=
          (BitVec.slice
            __opcode 0
            1)
        (decode_ST1B_MZ_P_BR_4
          Rm msz PNg
          Rn Zt N)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100000001#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b101#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b00#2 : (BitVec 2))))) : Bool) : Bool), 2215, (do
        let Rm :=
          (BitVec.slice
            __opcode
            16 5)
        let msz :=
          (BitVec.slice
            __opcode
            13 2)
        let PNg :=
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
            2 3)
        let N :=
          (BitVec.slice
            __opcode
            0 1)
        (decode_ST1H_MZ_P_BR_4
          Rm msz
          PNg Rn
          Zt N)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100000001#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b110#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b00#2 : (BitVec 2))))) : Bool) : Bool), 2216, (do
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
        let msz :=
          (BitVec.slice
            __opcode
            13
            2)
        let PNg :=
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
            2
            3)
        let N :=
          (BitVec.slice
            __opcode
            0
            1)
        (decode_ST1W_MZ_P_BR_4
          Rm
          msz
          PNg
          Rn
          Zt N)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100000001#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b111#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b00#2 : (BitVec 2))))) : Bool) : Bool), 2217, (do
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
        let msz :=
          (BitVec.slice
            __opcode
            13
            2)
        let PNg :=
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
            2
            3)
        let N :=
          (BitVec.slice
            __opcode
            0
            1)
        (decode_ST1D_MZ_P_BR_4
          Rm
          msz
          PNg
          Rn
          Zt
          N)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100000001#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b000#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (1#1 : (BitVec 1))))) : Bool) : Bool), 2218, (do
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
        let msz :=
          (BitVec.slice
            __opcode
            13
            2)
        let PNg :=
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
            1
            4)
        let N :=
          (BitVec.slice
            __opcode
            0
            1)
        (decode_STNT1B_MZ_P_BR_2
          Rm
          msz
          PNg
          Rn
          Zt
          N)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100000001#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b001#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (1#1 : (BitVec 1))))) : Bool) : Bool), 2219, (do
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
        let msz :=
          (BitVec.slice
            __opcode
            13
            2)
        let PNg :=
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
            1
            4)
        let N :=
          (BitVec.slice
            __opcode
            0
            1)
        (decode_STNT1H_MZ_P_BR_2
          Rm
          msz
          PNg
          Rn
          Zt
          N)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100000001#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b010#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (1#1 : (BitVec 1))))) : Bool) : Bool), 2220, (do
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
        let msz :=
          (BitVec.slice
            __opcode
            13
            2)
        let PNg :=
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
            1
            4)
        let N :=
          (BitVec.slice
            __opcode
            0
            1)
        (decode_STNT1W_MZ_P_BR_2
          Rm
          msz
          PNg
          Rn
          Zt
          N)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100000001#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b011#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (1#1 : (BitVec 1))))) : Bool) : Bool), 2221, (do
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
        let msz :=
          (BitVec.slice
            __opcode
            13
            2)
        let PNg :=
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
            1
            4)
        let N :=
          (BitVec.slice
            __opcode
            0
            1)
        (decode_STNT1D_MZ_P_BR_2
          Rm
          msz
          PNg
          Rn
          Zt
          N)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100000001#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b100#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b01#2 : (BitVec 2))))) : Bool) : Bool), 2222, (do
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
        let msz :=
          (BitVec.slice
            __opcode
            13
            2)
        let PNg :=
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
            2
            3)
        let N :=
          (BitVec.slice
            __opcode
            0
            1)
        (decode_STNT1B_MZ_P_BR_4
          Rm
          msz
          PNg
          Rn
          Zt
          N)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100000001#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b101#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b01#2 : (BitVec 2))))) : Bool) : Bool), 2223, (do
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
        let msz :=
          (BitVec.slice
            __opcode
            13
            2)
        let PNg :=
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
            2
            3)
        let N :=
          (BitVec.slice
            __opcode
            0
            1)
        (decode_STNT1H_MZ_P_BR_4
          Rm
          msz
          PNg
          Rn
          Zt
          N)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100000001#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b110#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b01#2 : (BitVec 2))))) : Bool) : Bool), 2224, (do
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
        let msz :=
          (BitVec.slice
            __opcode
            13
            2)
        let PNg :=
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
            2
            3)
        let N :=
          (BitVec.slice
            __opcode
            0
            1)
        (decode_STNT1W_MZ_P_BR_4
          Rm
          msz
          PNg
          Rn
          Zt
          N)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100000001#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b111#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b01#2 : (BitVec 2))))) : Bool) : Bool), 2225, (do
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
        let msz :=
          (BitVec.slice
            __opcode
            13
            2)
        let PNg :=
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
            2
            3)
        let N :=
          (BitVec.slice
            __opcode
            0
            1)
        (decode_STNT1D_MZ_P_BR_4
          Rm
          msz
          PNg
          Rn
          Zt
          N)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA04#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b000#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 2226, (do
        let imm4 :=
          (BitVec.slice
            __opcode
            16
            4)
        let msz :=
          (BitVec.slice
            __opcode
            13
            2)
        let PNg :=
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
            1
            4)
        let N :=
          (BitVec.slice
            __opcode
            0
            1)
        (decode_LD1B_MZ_P_BI_2
          imm4
          msz
          PNg
          Rn
          Zt
          N)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA04#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b001#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 2227, (do
        let imm4 :=
          (BitVec.slice
            __opcode
            16
            4)
        let msz :=
          (BitVec.slice
            __opcode
            13
            2)
        let PNg :=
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
            1
            4)
        let N :=
          (BitVec.slice
            __opcode
            0
            1)
        (decode_LD1H_MZ_P_BI_2
          imm4
          msz
          PNg
          Rn
          Zt
          N)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA04#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b010#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 2228, (do
        let imm4 :=
          (BitVec.slice
            __opcode
            16
            4)
        let msz :=
          (BitVec.slice
            __opcode
            13
            2)
        let PNg :=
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
            1
            4)
        let N :=
          (BitVec.slice
            __opcode
            0
            1)
        (decode_LD1W_MZ_P_BI_2
          imm4
          msz
          PNg
          Rn
          Zt
          N)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA04#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b011#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 2229, (do
        let imm4 :=
          (BitVec.slice
            __opcode
            16
            4)
        let msz :=
          (BitVec.slice
            __opcode
            13
            2)
        let PNg :=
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
            1
            4)
        let N :=
          (BitVec.slice
            __opcode
            0
            1)
        (decode_LD1D_MZ_P_BI_2
          imm4
          msz
          PNg
          Rn
          Zt
          N)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA04#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b100#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b00#2 : (BitVec 2))))) : Bool) : Bool), 2230, (do
        let imm4 :=
          (BitVec.slice
            __opcode
            16
            4)
        let msz :=
          (BitVec.slice
            __opcode
            13
            2)
        let PNg :=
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
            2
            3)
        let N :=
          (BitVec.slice
            __opcode
            0
            1)
        (decode_LD1B_MZ_P_BI_4
          imm4
          msz
          PNg
          Rn
          Zt
          N)
        (pure false))⟩ ]

end
end IsaWitness.Std.Cycle.RegistryV2.Model
