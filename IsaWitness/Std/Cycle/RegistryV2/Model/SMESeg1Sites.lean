/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Site
public import ArmFull.Fn.M1487

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.exception

def sMESeg1Sites (real : Type) [SailReal real] (__opcode : BitVec 32) : List (Site Bool) := [
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA04#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b101#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b00#2 : (BitVec 2))))) : Bool) : Bool), 2231, (do
        let imm4 := (BitVec.slice __opcode 16 4)
        let msz := (BitVec.slice __opcode 13 2)
        let PNg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 2 3)
        let N := (BitVec.slice __opcode 0 1)
        (decode_LD1H_MZ_P_BI_4 imm4 msz PNg Rn Zt N)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA04#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b110#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b00#2 : (BitVec 2))))) : Bool) : Bool), 2232, (do
        let imm4 := (BitVec.slice __opcode 16 4)
        let msz := (BitVec.slice __opcode 13 2)
        let PNg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 2 3)
        let N := (BitVec.slice __opcode 0 1)
        (decode_LD1W_MZ_P_BI_4 imm4 msz PNg Rn Zt N)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA04#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b111#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b00#2 : (BitVec 2))))) : Bool) : Bool), 2233, (do
        let imm4 := (BitVec.slice __opcode 16 4)
        let msz := (BitVec.slice __opcode 13 2)
        let PNg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 2 3)
        let N := (BitVec.slice __opcode 0 1)
        (decode_LD1D_MZ_P_BI_4 imm4 msz PNg Rn Zt N)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA04#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b000#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (1#1 : (BitVec 1))))) : Bool) : Bool), 2234, (do
        let imm4 := (BitVec.slice __opcode 16 4)
        let msz := (BitVec.slice __opcode 13 2)
        let PNg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 1 4)
        let N := (BitVec.slice __opcode 0 1)
        (decode_LDNT1B_MZ_P_BI_2 imm4 msz PNg Rn Zt N)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA04#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b001#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (1#1 : (BitVec 1))))) : Bool) : Bool), 2235, (do
        let imm4 := (BitVec.slice __opcode 16 4)
        let msz := (BitVec.slice __opcode 13 2)
        let PNg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 1 4)
        let N := (BitVec.slice __opcode 0 1)
        (decode_LDNT1H_MZ_P_BI_2 imm4 msz PNg Rn Zt N)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA04#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b010#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (1#1 : (BitVec 1))))) : Bool) : Bool), 2236, (do
        let imm4 := (BitVec.slice __opcode 16 4)
        let msz := (BitVec.slice __opcode 13 2)
        let PNg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 1 4)
        let N := (BitVec.slice __opcode 0 1)
        (decode_LDNT1W_MZ_P_BI_2 imm4 msz PNg Rn Zt N)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA04#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b011#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (1#1 : (BitVec 1))))) : Bool) : Bool), 2237, (do
        let imm4 := (BitVec.slice __opcode 16 4)
        let msz := (BitVec.slice __opcode 13 2)
        let PNg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 1 4)
        let N := (BitVec.slice __opcode 0 1)
        (decode_LDNT1D_MZ_P_BI_2 imm4 msz PNg Rn Zt N)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA04#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b100#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b01#2 : (BitVec 2))))) : Bool) : Bool), 2238, (do
        let imm4 := (BitVec.slice __opcode 16 4)
        let msz := (BitVec.slice __opcode 13 2)
        let PNg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 2 3)
        let N := (BitVec.slice __opcode 0 1)
        (decode_LDNT1B_MZ_P_BI_4 imm4 msz PNg Rn Zt N)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA04#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b101#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b01#2 : (BitVec 2))))) : Bool) : Bool), 2239, (do
        let imm4 := (BitVec.slice __opcode 16 4)
        let msz := (BitVec.slice __opcode 13 2)
        let PNg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 2 3)
        let N := (BitVec.slice __opcode 0 1)
        (decode_LDNT1H_MZ_P_BI_4 imm4 msz PNg Rn Zt N)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA04#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b110#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b01#2 : (BitVec 2))))) : Bool) : Bool), 2240, (do
        let imm4 := (BitVec.slice __opcode 16 4)
        let msz := (BitVec.slice __opcode 13 2)
        let PNg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 2 3)
        let N := (BitVec.slice __opcode 0 1)
        (decode_LDNT1W_MZ_P_BI_4 imm4 msz PNg Rn Zt N)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA04#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b111#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b01#2 : (BitVec 2))))) : Bool) : Bool), 2241, (do
        let imm4 := (BitVec.slice __opcode 16 4)
        let msz := (BitVec.slice __opcode 13 2)
        let PNg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 2 3)
        let N := (BitVec.slice __opcode 0 1)
        (decode_LDNT1D_MZ_P_BI_4 imm4 msz PNg Rn Zt N)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA06#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b000#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 2242, (do
        let imm4 := (BitVec.slice __opcode 16 4)
        let msz := (BitVec.slice __opcode 13 2)
        let PNg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 1 4)
        let N := (BitVec.slice __opcode 0 1)
        (decode_ST1B_MZ_P_BI_2 imm4 msz PNg Rn Zt N)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA06#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b001#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 2243, (do
        let imm4 := (BitVec.slice __opcode 16 4)
        let msz := (BitVec.slice __opcode 13 2)
        let PNg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 1 4)
        let N := (BitVec.slice __opcode 0 1)
        (decode_ST1H_MZ_P_BI_2 imm4 msz PNg Rn Zt N)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA06#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b010#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 2244, (do
        let imm4 := (BitVec.slice __opcode 16 4)
        let msz := (BitVec.slice __opcode 13 2)
        let PNg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 1 4)
        let N := (BitVec.slice __opcode 0 1)
        (decode_ST1W_MZ_P_BI_2 imm4 msz PNg Rn Zt
          N)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA06#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b011#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 2245, (do
        let imm4 :=
          (BitVec.slice __opcode 16 4)
        let msz :=
          (BitVec.slice __opcode 13 2)
        let PNg :=
          (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 1 4)
        let N := (BitVec.slice __opcode 0 1)
        (decode_ST1D_MZ_P_BI_2 imm4 msz PNg Rn
          Zt N)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA06#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b100#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b00#2 : (BitVec 2))))) : Bool) : Bool), 2246, (do
        let imm4 :=
          (BitVec.slice __opcode 16 4)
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
        (decode_ST1B_MZ_P_BI_4 imm4 msz
          PNg Rn Zt N)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA06#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b101#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b00#2 : (BitVec 2))))) : Bool) : Bool), 2247, (do
        let imm4 :=
          (BitVec.slice __opcode 16 4)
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
        (decode_ST1H_MZ_P_BI_4 imm4
          msz PNg Rn Zt N)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA06#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b110#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b00#2 : (BitVec 2))))) : Bool) : Bool), 2248, (do
        let imm4 :=
          (BitVec.slice __opcode
            16 4)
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
          (BitVec.slice __opcode 2
            3)
        let N :=
          (BitVec.slice __opcode 0
            1)
        (decode_ST1W_MZ_P_BI_4
          imm4 msz PNg Rn Zt N)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA06#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b111#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b00#2 : (BitVec 2))))) : Bool) : Bool), 2249, (do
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
        let Zt :=
          (BitVec.slice
            __opcode 2 3)
        let N :=
          (BitVec.slice
            __opcode 0 1)
        (decode_ST1D_MZ_P_BI_4
          imm4 msz PNg Rn Zt N)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA06#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b000#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (1#1 : (BitVec 1))))) : Bool) : Bool), 2250, (do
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
        let Zt :=
          (BitVec.slice
            __opcode 1 4)
        let N :=
          (BitVec.slice
            __opcode 0 1)
        (decode_STNT1B_MZ_P_BI_2
          imm4 msz PNg Rn
          Zt N)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA06#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b001#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (1#1 : (BitVec 1))))) : Bool) : Bool), 2251, (do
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
        let Zt :=
          (BitVec.slice
            __opcode 1
            4)
        let N :=
          (BitVec.slice
            __opcode 0
            1)
        (decode_STNT1H_MZ_P_BI_2
          imm4 msz PNg
          Rn Zt N)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA06#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b010#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (1#1 : (BitVec 1))))) : Bool) : Bool), 2252, (do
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
        let Zt :=
          (BitVec.slice
            __opcode
            1 4)
        let N :=
          (BitVec.slice
            __opcode
            0 1)
        (decode_STNT1W_MZ_P_BI_2
          imm4 msz
          PNg Rn
          Zt N)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA06#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b011#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (1#1 : (BitVec 1))))) : Bool) : Bool), 2253, (do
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
        (decode_STNT1D_MZ_P_BI_2
          imm4
          msz
          PNg
          Rn
          Zt N)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA06#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b100#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b01#2 : (BitVec 2))))) : Bool) : Bool), 2254, (do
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
        (decode_STNT1B_MZ_P_BI_4
          imm4
          msz
          PNg
          Rn
          Zt
          N)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA06#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b101#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b01#2 : (BitVec 2))))) : Bool) : Bool), 2255, (do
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
        (decode_STNT1H_MZ_P_BI_4
          imm4
          msz
          PNg
          Rn
          Zt
          N)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA06#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b110#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b01#2 : (BitVec 2))))) : Bool) : Bool), 2256, (do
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
        (decode_STNT1W_MZ_P_BI_4
          imm4
          msz
          PNg
          Rn
          Zt
          N)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA06#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b111#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b01#2 : (BitVec 2))))) : Bool) : Bool), 2257, (do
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
        (decode_STNT1D_MZ_P_BI_4
          imm4
          msz
          PNg
          Rn
          Zt
          N)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10000000100#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 4 2)) == (0b000#3 : (BitVec 3)))) : Bool) : Bool), 2258, (do
        let Zm :=
          (BitVec.slice
            __opcode
            16
            5)
        let Pm :=
          (BitVec.slice
            __opcode
            13
            3)
        let Pn :=
          (BitVec.slice
            __opcode
            10
            3)
        let Zn :=
          (BitVec.slice
            __opcode
            5
            5)
        let S :=
          (BitVec.slice
            __opcode
            4
            1)
        let ZAda :=
          (BitVec.slice
            __opcode
            0
            2)
        (decode_FMOPA_ZA_PP_ZZ_32 (real := real)
          Zm
          Pm
          Pn
          Zn
          S
          ZAda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10000000100#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 4 2)) == (0b100#3 : (BitVec 3)))) : Bool) : Bool), 2259, (do
        let Zm :=
          (BitVec.slice
            __opcode
            16
            5)
        let Pm :=
          (BitVec.slice
            __opcode
            13
            3)
        let Pn :=
          (BitVec.slice
            __opcode
            10
            3)
        let Zn :=
          (BitVec.slice
            __opcode
            5
            5)
        let S :=
          (BitVec.slice
            __opcode
            4
            1)
        let ZAda :=
          (BitVec.slice
            __opcode
            0
            2)
        (decode_FMOPS_ZA_PP_ZZ_32 (real := real)
          Zm
          Pm
          Pn
          Zn
          S
          ZAda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10000000110#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 4 3)) == (0b00#2 : (BitVec 2)))) : Bool) : Bool), 2260, (do
        let Zm :=
          (BitVec.slice
            __opcode
            16
            5)
        let Pm :=
          (BitVec.slice
            __opcode
            13
            3)
        let Pn :=
          (BitVec.slice
            __opcode
            10
            3)
        let Zn :=
          (BitVec.slice
            __opcode
            5
            5)
        let S :=
          (BitVec.slice
            __opcode
            4
            1)
        let ZAda :=
          (BitVec.slice
            __opcode
            0
            3)
        (decode_FMOPA_ZA_PP_ZZ_64 (real := real)
          Zm
          Pm
          Pn
          Zn
          S
          ZAda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10000000110#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 4 3)) == (0b10#2 : (BitVec 2)))) : Bool) : Bool), 2261, (do
        let Zm :=
          (BitVec.slice
            __opcode
            16
            5)
        let Pm :=
          (BitVec.slice
            __opcode
            13
            3)
        let Pn :=
          (BitVec.slice
            __opcode
            10
            3)
        let Zn :=
          (BitVec.slice
            __opcode
            5
            5)
        let S :=
          (BitVec.slice
            __opcode
            4
            1)
        let ZAda :=
          (BitVec.slice
            __opcode
            0
            3)
        (decode_FMOPS_ZA_PP_ZZ_64 (real := real)
          Zm
          Pm
          Pn
          Zn
          S
          ZAda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10000001100#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 4 2)) == (0b000#3 : (BitVec 3)))) : Bool) : Bool), 2262, (do
        let Zm :=
          (BitVec.slice
            __opcode
            16
            5)
        let Pm :=
          (BitVec.slice
            __opcode
            13
            3)
        let Pn :=
          (BitVec.slice
            __opcode
            10
            3)
        let Zn :=
          (BitVec.slice
            __opcode
            5
            5)
        let S :=
          (BitVec.slice
            __opcode
            4
            1)
        let ZAda :=
          (BitVec.slice
            __opcode
            0
            2)
        (decode_BFMOPA_ZA32_PP_ZZ__ (real := real)
          Zm
          Pm
          Pn
          Zn
          S
          ZAda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10000001100#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 4 2)) == (0b100#3 : (BitVec 3)))) : Bool) : Bool), 2263, (do
        let Zm :=
          (BitVec.slice
            __opcode
            16
            5)
        let Pm :=
          (BitVec.slice
            __opcode
            13
            3)
        let Pn :=
          (BitVec.slice
            __opcode
            10
            3)
        let Zn :=
          (BitVec.slice
            __opcode
            5
            5)
        let S :=
          (BitVec.slice
            __opcode
            4
            1)
        let ZAda :=
          (BitVec.slice
            __opcode
            0
            2)
        (decode_BFMOPS_ZA32_PP_ZZ__ (real := real)
          Zm
          Pm
          Pn
          Zn
          S
          ZAda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10000001101#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 4 2)) == (0b000#3 : (BitVec 3)))) : Bool) : Bool), 2264, (do
        let Zm :=
          (BitVec.slice
            __opcode
            16
            5)
        let Pm :=
          (BitVec.slice
            __opcode
            13
            3)
        let Pn :=
          (BitVec.slice
            __opcode
            10
            3)
        let Zn :=
          (BitVec.slice
            __opcode
            5
            5)
        let S :=
          (BitVec.slice
            __opcode
            4
            1)
        let ZAda :=
          (BitVec.slice
            __opcode
            0
            2)
        (decode_FMOPA_ZA32_PP_ZZ_16 (real := real)
          Zm
          Pm
          Pn
          Zn
          S
          ZAda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10000001101#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 4 2)) == (0b100#3 : (BitVec 3)))) : Bool) : Bool), 2265, (do
        let Zm :=
          (BitVec.slice
            __opcode
            16
            5)
        let Pm :=
          (BitVec.slice
            __opcode
            13
            3)
        let Pn :=
          (BitVec.slice
            __opcode
            10
            3)
        let Zn :=
          (BitVec.slice
            __opcode
            5
            5)
        let S :=
          (BitVec.slice
            __opcode
            4
            1)
        let ZAda :=
          (BitVec.slice
            __opcode
            0
            2)
        (decode_FMOPS_ZA32_PP_ZZ_16 (real := real)
          Zm
          Pm
          Pn
          Zn
          S
          ZAda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100000100#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 4 2)) == (0b000#3 : (BitVec 3)))) : Bool) : Bool), 2266, (do
        let u0 :=
          (BitVec.slice
            __opcode
            24
            1)
        let u1 :=
          (BitVec.slice
            __opcode
            21
            1)
        let Zm :=
          (BitVec.slice
            __opcode
            16
            5)
        let Pm :=
          (BitVec.slice
            __opcode
            13
            3)
        let Pn :=
          (BitVec.slice
            __opcode
            10
            3)
        let Zn :=
          (BitVec.slice
            __opcode
            5
            5)
        let S :=
          (BitVec.slice
            __opcode
            4
            1)
        let ZAda :=
          (BitVec.slice
            __opcode
            0
            2)
        (decode_SMOPA_ZA_PP_ZZ_32
          u0
          u1
          Zm
          Pm
          Pn
          Zn
          S
          ZAda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10100000101#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 4 2)) == (0b000#3 : (BitVec 3)))) : Bool) : Bool), 2267, (do
        let u0 :=
          (BitVec.slice
            __opcode
            24
            1)
        let u1 :=
          (BitVec.slice
            __opcode
            21
            1)
        let Zm :=
          (BitVec.slice
            __opcode
            16
            5)
        let Pm :=
          (BitVec.slice
            __opcode
            13
            3)
        let Pn :=
          (BitVec.slice
            __opcode
            10
            3)
        let Zn :=
          (BitVec.slice
            __opcode
            5
            5)
        let S :=
          (BitVec.slice
            __opcode
            4
            1)
        let ZAda :=
          (BitVec.slice
            __opcode
            0
            2)
        (decode_SUMOPA_ZA_PP_ZZ_32
          u0
          u1
          Zm
          Pm
          Pn
          Zn
          S
          ZAda)
        (pure false))⟩ ]

end
end IsaWitness.Std.Cycle.RegistryV2.Model
