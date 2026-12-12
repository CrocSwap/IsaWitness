/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Site
public import ArmFull.Fn.M1490

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.exception

def sMESeg4Sites (__opcode : BitVec 32) : List (Site Bool) := [
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100001000#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b110#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 3 2)) == (0b10#2 : (BitVec 2))))) : Bool) : Bool), 2343, (do
        let Rm := (BitVec.slice __opcode 16 5)
        let msz := (BitVec.slice __opcode 13 2)
        let PNg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let T := (BitVec.slice __opcode 4 1)
        let N := (BitVec.slice __opcode 3 1)
        let Zt := (BitVec.slice __opcode 0 2)
        (decode_LDNT1W_MZx_P_BR_4x4 Rm msz PNg Rn T N Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100001000#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b111#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 3 2)) == (0b10#2 : (BitVec 2))))) : Bool) : Bool), 2344, (do
        let Rm := (BitVec.slice __opcode 16 5)
        let msz := (BitVec.slice __opcode 13 2)
        let PNg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let T := (BitVec.slice __opcode 4 1)
        let N := (BitVec.slice __opcode 3 1)
        let Zt := (BitVec.slice __opcode 0 2)
        (decode_LDNT1D_MZx_P_BR_4x4 Rm msz PNg Rn T N Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100001001#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b000#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 3 3)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 2345, (do
        let Rm := (BitVec.slice __opcode 16 5)
        let msz := (BitVec.slice __opcode 13 2)
        let PNg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let T := (BitVec.slice __opcode 4 1)
        let N := (BitVec.slice __opcode 3 1)
        let Zt := (BitVec.slice __opcode 0 3)
        (decode_ST1B_MZx_P_BR_2x8 Rm msz PNg Rn T N Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100001001#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b001#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 3 3)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 2346, (do
        let Rm := (BitVec.slice __opcode 16 5)
        let msz := (BitVec.slice __opcode 13 2)
        let PNg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let T := (BitVec.slice __opcode 4 1)
        let N := (BitVec.slice __opcode 3 1)
        let Zt := (BitVec.slice __opcode 0 3)
        (decode_ST1H_MZx_P_BR_2x8 Rm msz PNg Rn T N Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100001001#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b010#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 3 3)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 2347, (do
        let Rm := (BitVec.slice __opcode 16 5)
        let msz := (BitVec.slice __opcode 13 2)
        let PNg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let T := (BitVec.slice __opcode 4 1)
        let N := (BitVec.slice __opcode 3 1)
        let Zt := (BitVec.slice __opcode 0 3)
        (decode_ST1W_MZx_P_BR_2x8 Rm msz PNg Rn T N Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100001001#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b011#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 3 3)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 2348, (do
        let Rm := (BitVec.slice __opcode 16 5)
        let msz := (BitVec.slice __opcode 13 2)
        let PNg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let T := (BitVec.slice __opcode 4 1)
        let N := (BitVec.slice __opcode 3 1)
        let Zt := (BitVec.slice __opcode 0 3)
        (decode_ST1D_MZx_P_BR_2x8 Rm msz PNg Rn T N Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100001001#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b100#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 3 2)) == (0b00#2 : (BitVec 2))))) : Bool) : Bool), 2349, (do
        let Rm := (BitVec.slice __opcode 16 5)
        let msz := (BitVec.slice __opcode 13 2)
        let PNg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let T := (BitVec.slice __opcode 4 1)
        let N := (BitVec.slice __opcode 3 1)
        let Zt := (BitVec.slice __opcode 0 2)
        (decode_ST1B_MZx_P_BR_4x4 Rm msz PNg Rn T N Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100001001#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b101#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 3 2)) == (0b00#2 : (BitVec 2))))) : Bool) : Bool), 2350, (do
        let Rm := (BitVec.slice __opcode 16 5)
        let msz := (BitVec.slice __opcode 13 2)
        let PNg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let T := (BitVec.slice __opcode 4 1)
        let N := (BitVec.slice __opcode 3 1)
        let Zt := (BitVec.slice __opcode 0 2)
        (decode_ST1H_MZx_P_BR_4x4 Rm msz PNg Rn T N Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100001001#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b110#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 3 2)) == (0b00#2 : (BitVec 2))))) : Bool) : Bool), 2351, (do
        let Rm := (BitVec.slice __opcode 16 5)
        let msz := (BitVec.slice __opcode 13 2)
        let PNg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let T := (BitVec.slice __opcode 4 1)
        let N := (BitVec.slice __opcode 3 1)
        let Zt := (BitVec.slice __opcode 0 2)
        (decode_ST1W_MZx_P_BR_4x4 Rm msz PNg Rn T N Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100001001#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b111#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 3 2)) == (0b00#2 : (BitVec 2))))) : Bool) : Bool), 2352, (do
        let Rm := (BitVec.slice __opcode 16 5)
        let msz := (BitVec.slice __opcode 13 2)
        let PNg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let T := (BitVec.slice __opcode 4 1)
        let N := (BitVec.slice __opcode 3 1)
        let Zt := (BitVec.slice __opcode 0 2)
        (decode_ST1D_MZx_P_BR_4x4 Rm msz PNg Rn T N Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100001001#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b000#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 3 3)) == (1#1 : (BitVec 1))))) : Bool) : Bool), 2353, (do
        let Rm := (BitVec.slice __opcode 16 5)
        let msz := (BitVec.slice __opcode 13 2)
        let PNg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let T := (BitVec.slice __opcode 4 1)
        let N := (BitVec.slice __opcode 3 1)
        let Zt := (BitVec.slice __opcode 0 3)
        (decode_STNT1B_MZx_P_BR_2x8 Rm msz PNg Rn T N Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100001001#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b001#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 3 3)) == (1#1 : (BitVec 1))))) : Bool) : Bool), 2354, (do
        let Rm := (BitVec.slice __opcode 16 5)
        let msz := (BitVec.slice __opcode 13 2)
        let PNg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let T := (BitVec.slice __opcode 4 1)
        let N := (BitVec.slice __opcode 3 1)
        let Zt := (BitVec.slice __opcode 0 3)
        (decode_STNT1H_MZx_P_BR_2x8 Rm msz PNg Rn T N Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100001001#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b010#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 3 3)) == (1#1 : (BitVec 1))))) : Bool) : Bool), 2355, (do
        let Rm := (BitVec.slice __opcode 16 5)
        let msz := (BitVec.slice __opcode 13 2)
        let PNg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let T := (BitVec.slice __opcode 4 1)
        let N := (BitVec.slice __opcode 3 1)
        let Zt := (BitVec.slice __opcode 0 3)
        (decode_STNT1W_MZx_P_BR_2x8 Rm msz PNg Rn T N
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100001001#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b011#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 3 3)) == (1#1 : (BitVec 1))))) : Bool) : Bool), 2356, (do
        let Rm := (BitVec.slice __opcode 16 5)
        let msz := (BitVec.slice __opcode 13 2)
        let PNg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let T := (BitVec.slice __opcode 4 1)
        let N := (BitVec.slice __opcode 3 1)
        let Zt := (BitVec.slice __opcode 0 3)
        (decode_STNT1D_MZx_P_BR_2x8 Rm msz PNg Rn
          T N Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100001001#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b100#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 3 2)) == (0b10#2 : (BitVec 2))))) : Bool) : Bool), 2357, (do
        let Rm := (BitVec.slice __opcode 16 5)
        let msz :=
          (BitVec.slice __opcode 13 2)
        let PNg :=
          (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let T := (BitVec.slice __opcode 4 1)
        let N := (BitVec.slice __opcode 3 1)
        let Zt := (BitVec.slice __opcode 0 2)
        (decode_STNT1B_MZx_P_BR_4x4 Rm msz PNg
          Rn T N Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100001001#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b101#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 3 2)) == (0b10#2 : (BitVec 2))))) : Bool) : Bool), 2358, (do
        let Rm :=
          (BitVec.slice __opcode 16 5)
        let msz :=
          (BitVec.slice __opcode 13 2)
        let PNg :=
          (BitVec.slice __opcode 10 3)
        let Rn :=
          (BitVec.slice __opcode 5 5)
        let T :=
          (BitVec.slice __opcode 4 1)
        let N :=
          (BitVec.slice __opcode 3 1)
        let Zt :=
          (BitVec.slice __opcode 0 2)
        (decode_STNT1H_MZx_P_BR_4x4 Rm msz
          PNg Rn T N Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100001001#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b110#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 3 2)) == (0b10#2 : (BitVec 2))))) : Bool) : Bool), 2359, (do
        let Rm :=
          (BitVec.slice __opcode 16 5)
        let msz :=
          (BitVec.slice __opcode 13 2)
        let PNg :=
          (BitVec.slice __opcode 10 3)
        let Rn :=
          (BitVec.slice __opcode 5 5)
        let T :=
          (BitVec.slice __opcode 4 1)
        let N :=
          (BitVec.slice __opcode 3 1)
        let Zt :=
          (BitVec.slice __opcode 0 2)
        (decode_STNT1W_MZx_P_BR_4x4 Rm
          msz PNg Rn T N Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100001001#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b111#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 3 2)) == (0b10#2 : (BitVec 2))))) : Bool) : Bool), 2360, (do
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
        let T :=
          (BitVec.slice __opcode 4
            1)
        let N :=
          (BitVec.slice __opcode 3
            1)
        let Zt :=
          (BitVec.slice __opcode 0
            2)
        (decode_STNT1D_MZx_P_BR_4x4
          Rm msz PNg Rn T N Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA14#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b000#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 3 3)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 2361, (do
        let imm4 :=
          (BitVec.slice
            __opcode 16 4)
        let msz :=
          (BitVec.slice
            __opcode 13 2)
        let PNg :=
          (BitVec.slice
            __opcode 10 3)
        let Rn :=
          (BitVec.slice
            __opcode 5 5)
        let T :=
          (BitVec.slice
            __opcode 4 1)
        let N :=
          (BitVec.slice
            __opcode 3 1)
        let Zt :=
          (BitVec.slice
            __opcode 0 3)
        (decode_LD1B_MZx_P_BI_2x8
          imm4 msz PNg Rn T N
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA14#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b001#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 3 3)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 2362, (do
        let imm4 :=
          (BitVec.slice
            __opcode 16 4)
        let msz :=
          (BitVec.slice
            __opcode 13 2)
        let PNg :=
          (BitVec.slice
            __opcode 10 3)
        let Rn :=
          (BitVec.slice
            __opcode 5 5)
        let T :=
          (BitVec.slice
            __opcode 4 1)
        let N :=
          (BitVec.slice
            __opcode 3 1)
        let Zt :=
          (BitVec.slice
            __opcode 0 3)
        (decode_LD1H_MZx_P_BI_2x8
          imm4 msz PNg Rn
          T N Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA14#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b010#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 3 3)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 2363, (do
        let imm4 :=
          (BitVec.slice
            __opcode
            16 4)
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
        let T :=
          (BitVec.slice
            __opcode 4
            1)
        let N :=
          (BitVec.slice
            __opcode 3
            1)
        let Zt :=
          (BitVec.slice
            __opcode 0
            3)
        (decode_LD1W_MZx_P_BI_2x8
          imm4 msz PNg
          Rn T N Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA14#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b011#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 3 3)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 2364, (do
        let imm4 :=
          (BitVec.slice
            __opcode
            16 4)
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
        let T :=
          (BitVec.slice
            __opcode
            4 1)
        let N :=
          (BitVec.slice
            __opcode
            3 1)
        let Zt :=
          (BitVec.slice
            __opcode
            0 3)
        (decode_LD1D_MZx_P_BI_2x8
          imm4 msz
          PNg Rn T
          N Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA14#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b000#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 3 3)) == (1#1 : (BitVec 1))))) : Bool) : Bool), 2365, (do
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
        let T :=
          (BitVec.slice
            __opcode
            4
            1)
        let N :=
          (BitVec.slice
            __opcode
            3
            1)
        let Zt :=
          (BitVec.slice
            __opcode
            0
            3)
        (decode_LDNT1B_MZx_P_BI_2x8
          imm4
          msz
          PNg
          Rn T
          N Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA14#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b001#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 3 3)) == (1#1 : (BitVec 1))))) : Bool) : Bool), 2366, (do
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
        let T :=
          (BitVec.slice
            __opcode
            4
            1)
        let N :=
          (BitVec.slice
            __opcode
            3
            1)
        let Zt :=
          (BitVec.slice
            __opcode
            0
            3)
        (decode_LDNT1H_MZx_P_BI_2x8
          imm4
          msz
          PNg
          Rn
          T
          N
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA14#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b010#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 3 3)) == (1#1 : (BitVec 1))))) : Bool) : Bool), 2367, (do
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
        let T :=
          (BitVec.slice
            __opcode
            4
            1)
        let N :=
          (BitVec.slice
            __opcode
            3
            1)
        let Zt :=
          (BitVec.slice
            __opcode
            0
            3)
        (decode_LDNT1W_MZx_P_BI_2x8
          imm4
          msz
          PNg
          Rn
          T
          N
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA14#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b011#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 3 3)) == (1#1 : (BitVec 1))))) : Bool) : Bool), 2368, (do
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
        let T :=
          (BitVec.slice
            __opcode
            4
            1)
        let N :=
          (BitVec.slice
            __opcode
            3
            1)
        let Zt :=
          (BitVec.slice
            __opcode
            0
            3)
        (decode_LDNT1D_MZx_P_BI_2x8
          imm4
          msz
          PNg
          Rn
          T
          N
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA14#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b100#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 3 2)) == (0b00#2 : (BitVec 2))))) : Bool) : Bool), 2369, (do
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
        let T :=
          (BitVec.slice
            __opcode
            4
            1)
        let N :=
          (BitVec.slice
            __opcode
            3
            1)
        let Zt :=
          (BitVec.slice
            __opcode
            0
            2)
        (decode_LD1B_MZx_P_BI_4x4
          imm4
          msz
          PNg
          Rn
          T
          N
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA14#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b101#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 3 2)) == (0b00#2 : (BitVec 2))))) : Bool) : Bool), 2370, (do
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
        let T :=
          (BitVec.slice
            __opcode
            4
            1)
        let N :=
          (BitVec.slice
            __opcode
            3
            1)
        let Zt :=
          (BitVec.slice
            __opcode
            0
            2)
        (decode_LD1H_MZx_P_BI_4x4
          imm4
          msz
          PNg
          Rn
          T
          N
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA14#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b110#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 3 2)) == (0b00#2 : (BitVec 2))))) : Bool) : Bool), 2371, (do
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
        let T :=
          (BitVec.slice
            __opcode
            4
            1)
        let N :=
          (BitVec.slice
            __opcode
            3
            1)
        let Zt :=
          (BitVec.slice
            __opcode
            0
            2)
        (decode_LD1W_MZx_P_BI_4x4
          imm4
          msz
          PNg
          Rn
          T
          N
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA14#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b111#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 3 2)) == (0b00#2 : (BitVec 2))))) : Bool) : Bool), 2372, (do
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
        let T :=
          (BitVec.slice
            __opcode
            4
            1)
        let N :=
          (BitVec.slice
            __opcode
            3
            1)
        let Zt :=
          (BitVec.slice
            __opcode
            0
            2)
        (decode_LD1D_MZx_P_BI_4x4
          imm4
          msz
          PNg
          Rn
          T
          N
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA14#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b100#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 3 2)) == (0b10#2 : (BitVec 2))))) : Bool) : Bool), 2373, (do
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
        let T :=
          (BitVec.slice
            __opcode
            4
            1)
        let N :=
          (BitVec.slice
            __opcode
            3
            1)
        let Zt :=
          (BitVec.slice
            __opcode
            0
            2)
        (decode_LDNT1B_MZx_P_BI_4x4
          imm4
          msz
          PNg
          Rn
          T
          N
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA14#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b101#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 3 2)) == (0b10#2 : (BitVec 2))))) : Bool) : Bool), 2374, (do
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
        let T :=
          (BitVec.slice
            __opcode
            4
            1)
        let N :=
          (BitVec.slice
            __opcode
            3
            1)
        let Zt :=
          (BitVec.slice
            __opcode
            0
            2)
        (decode_LDNT1H_MZx_P_BI_4x4
          imm4
          msz
          PNg
          Rn
          T
          N
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA14#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b110#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 3 2)) == (0b10#2 : (BitVec 2))))) : Bool) : Bool), 2375, (do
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
        let T :=
          (BitVec.slice
            __opcode
            4
            1)
        let N :=
          (BitVec.slice
            __opcode
            3
            1)
        let Zt :=
          (BitVec.slice
            __opcode
            0
            2)
        (decode_LDNT1W_MZx_P_BI_4x4
          imm4
          msz
          PNg
          Rn
          T
          N
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA14#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b111#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 3 2)) == (0b10#2 : (BitVec 2))))) : Bool) : Bool), 2376, (do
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
        let T :=
          (BitVec.slice
            __opcode
            4
            1)
        let N :=
          (BitVec.slice
            __opcode
            3
            1)
        let Zt :=
          (BitVec.slice
            __opcode
            0
            2)
        (decode_LDNT1D_MZx_P_BI_4x4
          imm4
          msz
          PNg
          Rn
          T
          N
          Zt)
        (pure false))⟩ ]

end
end IsaWitness.Std.Cycle.RegistryV2.Model
