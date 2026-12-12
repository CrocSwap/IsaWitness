/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Site
public import ArmFull.Fn.M1083

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.exception

def sVESeg5Sites (__opcode : BitVec 32) : List (Site Bool) := [
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x25#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b100#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1)))))) : Bool) : Bool), 1264, (do
        let size := (BitVec.slice __opcode 22 2)
        let imm5 := (BitVec.slice __opcode 16 5)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let ne := (BitVec.slice __opcode 4 1)
        let Pd := (BitVec.slice __opcode 0 4)
        (decode_CMPEQ_P_P_ZI__ size imm5 Pg Zn ne Pd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x25#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b100#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (1#1 : (BitVec 1)))))) : Bool) : Bool), 1265, (do
        let size := (BitVec.slice __opcode 22 2)
        let imm5 := (BitVec.slice __opcode 16 5)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let ne := (BitVec.slice __opcode 4 1)
        let Pd := (BitVec.slice __opcode 0 4)
        (decode_CMPNE_P_P_ZI__ size imm5 Pg Zn ne Pd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x24#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 13 13)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1)))))) : Bool) : Bool), 1266, (do
        let size := (BitVec.slice __opcode 22 2)
        let imm7 := (BitVec.slice __opcode 14 7)
        let lt := (BitVec.slice __opcode 13 1)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let ne := (BitVec.slice __opcode 4 1)
        let Pd := (BitVec.slice __opcode 0 4)
        (decode_CMPHS_P_P_ZI__ size imm7 lt Pg Zn ne Pd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x24#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 13 13)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (1#1 : (BitVec 1)))))) : Bool) : Bool), 1267, (do
        let size := (BitVec.slice __opcode 22 2)
        let imm7 := (BitVec.slice __opcode 14 7)
        let lt := (BitVec.slice __opcode 13 1)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let ne := (BitVec.slice __opcode 4 1)
        let Pd := (BitVec.slice __opcode 0 4)
        (decode_CMPHI_P_P_ZI__ size imm7 lt Pg Zn ne Pd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x24#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 13 13)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1)))))) : Bool) : Bool), 1268, (do
        let size := (BitVec.slice __opcode 22 2)
        let imm7 := (BitVec.slice __opcode 14 7)
        let lt := (BitVec.slice __opcode 13 1)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let ne := (BitVec.slice __opcode 4 1)
        let Pd := (BitVec.slice __opcode 0 4)
        (decode_CMPLO_P_P_ZI__ size imm7 lt Pg Zn ne Pd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x24#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 13 13)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (1#1 : (BitVec 1)))))) : Bool) : Bool), 1269, (do
        let size := (BitVec.slice __opcode 22 2)
        let imm7 := (BitVec.slice __opcode 14 7)
        let lt := (BitVec.slice __opcode 13 1)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let ne := (BitVec.slice __opcode 4 1)
        let Pd := (BitVec.slice __opcode 0 4)
        (decode_CMPLS_P_P_ZI__ size imm7 lt Pg Zn ne Pd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x25#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b000#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1)))))) : Bool) : Bool), 1270, (do
        let size := (BitVec.slice __opcode 22 2)
        let imm5 := (BitVec.slice __opcode 16 5)
        let lt := (BitVec.slice __opcode 13 1)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let ne := (BitVec.slice __opcode 4 1)
        let Pd := (BitVec.slice __opcode 0 4)
        (decode_CMPGE_P_P_ZI__ size imm5 lt Pg Zn ne Pd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x25#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b000#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (1#1 : (BitVec 1)))))) : Bool) : Bool), 1271, (do
        let size := (BitVec.slice __opcode 22 2)
        let imm5 := (BitVec.slice __opcode 16 5)
        let lt := (BitVec.slice __opcode 13 1)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let ne := (BitVec.slice __opcode 4 1)
        let Pd := (BitVec.slice __opcode 0 4)
        (decode_CMPGT_P_P_ZI__ size imm5 lt Pg Zn ne Pd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x25#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b001#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1)))))) : Bool) : Bool), 1272, (do
        let size := (BitVec.slice __opcode 22 2)
        let imm5 := (BitVec.slice __opcode 16 5)
        let lt := (BitVec.slice __opcode 13 1)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let ne := (BitVec.slice __opcode 4 1)
        let Pd := (BitVec.slice __opcode 0 4)
        (decode_CMPLT_P_P_ZI__ size imm5 lt Pg Zn ne Pd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x25#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b001#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (1#1 : (BitVec 1)))))) : Bool) : Bool), 1273, (do
        let size := (BitVec.slice __opcode 22 2)
        let imm5 := (BitVec.slice __opcode 16 5)
        let lt := (BitVec.slice __opcode 13 1)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let ne := (BitVec.slice __opcode 4 1)
        let Pd := (BitVec.slice __opcode 0 4)
        (decode_CMPLE_P_P_ZI__ size imm5 lt Pg Zn ne Pd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x24#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b001#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1)))))) : Bool) : Bool), 1274, (do
        let size := (BitVec.slice __opcode 22 2)
        let Zm := (BitVec.slice __opcode 16 5)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let ne := (BitVec.slice __opcode 4 1)
        let Pd := (BitVec.slice __opcode 0 4)
        (decode_CMPEQ_P_P_ZW__ size Zm Pg Zn ne Pd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x24#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b001#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (1#1 : (BitVec 1)))))) : Bool) : Bool), 1275, (do
        let size := (BitVec.slice __opcode 22 2)
        let Zm := (BitVec.slice __opcode 16 5)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let ne := (BitVec.slice __opcode 4 1)
        let Pd := (BitVec.slice __opcode 0 4)
        (decode_CMPNE_P_P_ZW__ size Zm Pg Zn ne Pd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x24#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b110#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1)))))) : Bool) : Bool), 1276, (do
        let size := (BitVec.slice __opcode 22 2)
        let Zm := (BitVec.slice __opcode 16 5)
        let U := (BitVec.slice __opcode 15 1)
        let lt := (BitVec.slice __opcode 13 1)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let ne := (BitVec.slice __opcode 4 1)
        let Pd := (BitVec.slice __opcode 0 4)
        (decode_CMPHS_P_P_ZW__ size Zm U lt Pg Zn ne
          Pd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x24#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b110#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (1#1 : (BitVec 1)))))) : Bool) : Bool), 1277, (do
        let size := (BitVec.slice __opcode 22 2)
        let Zm := (BitVec.slice __opcode 16 5)
        let U := (BitVec.slice __opcode 15 1)
        let lt := (BitVec.slice __opcode 13 1)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let ne := (BitVec.slice __opcode 4 1)
        let Pd := (BitVec.slice __opcode 0 4)
        (decode_CMPHI_P_P_ZW__ size Zm U lt Pg Zn
          ne Pd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x24#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b111#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1)))))) : Bool) : Bool), 1278, (do
        let size :=
          (BitVec.slice __opcode 22 2)
        let Zm := (BitVec.slice __opcode 16 5)
        let U := (BitVec.slice __opcode 15 1)
        let lt := (BitVec.slice __opcode 13 1)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let ne := (BitVec.slice __opcode 4 1)
        let Pd := (BitVec.slice __opcode 0 4)
        (decode_CMPLO_P_P_ZW__ size Zm U lt Pg
          Zn ne Pd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x24#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b111#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (1#1 : (BitVec 1)))))) : Bool) : Bool), 1279, (do
        let size :=
          (BitVec.slice __opcode 22 2)
        let Zm :=
          (BitVec.slice __opcode 16 5)
        let U :=
          (BitVec.slice __opcode 15 1)
        let lt :=
          (BitVec.slice __opcode 13 1)
        let Pg :=
          (BitVec.slice __opcode 10 3)
        let Zn :=
          (BitVec.slice __opcode 5 5)
        let ne :=
          (BitVec.slice __opcode 4 1)
        let Pd :=
          (BitVec.slice __opcode 0 4)
        (decode_CMPLS_P_P_ZW__ size Zm U
          lt Pg Zn ne Pd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x24#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b010#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1)))))) : Bool) : Bool), 1280, (do
        let size :=
          (BitVec.slice __opcode 22 2)
        let Zm :=
          (BitVec.slice __opcode 16 5)
        let U :=
          (BitVec.slice __opcode 15 1)
        let lt :=
          (BitVec.slice __opcode 13 1)
        let Pg :=
          (BitVec.slice __opcode 10 3)
        let Zn :=
          (BitVec.slice __opcode 5 5)
        let ne :=
          (BitVec.slice __opcode 4 1)
        let Pd :=
          (BitVec.slice __opcode 0 4)
        (decode_CMPGE_P_P_ZW__ size Zm
          U lt Pg Zn ne Pd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x24#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b010#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (1#1 : (BitVec 1)))))) : Bool) : Bool), 1281, (do
        let size :=
          (BitVec.slice __opcode
            22 2)
        let Zm :=
          (BitVec.slice __opcode
            16 5)
        let U :=
          (BitVec.slice __opcode
            15 1)
        let lt :=
          (BitVec.slice __opcode
            13 1)
        let Pg :=
          (BitVec.slice __opcode
            10 3)
        let Zn :=
          (BitVec.slice __opcode 5
            5)
        let ne :=
          (BitVec.slice __opcode 4
            1)
        let Pd :=
          (BitVec.slice __opcode 0
            4)
        (decode_CMPGT_P_P_ZW__
          size Zm U lt Pg Zn ne Pd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x24#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b011#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1)))))) : Bool) : Bool), 1282, (do
        let size :=
          (BitVec.slice
            __opcode 22 2)
        let Zm :=
          (BitVec.slice
            __opcode 16 5)
        let U :=
          (BitVec.slice
            __opcode 15 1)
        let lt :=
          (BitVec.slice
            __opcode 13 1)
        let Pg :=
          (BitVec.slice
            __opcode 10 3)
        let Zn :=
          (BitVec.slice
            __opcode 5 5)
        let ne :=
          (BitVec.slice
            __opcode 4 1)
        let Pd :=
          (BitVec.slice
            __opcode 0 4)
        (decode_CMPLT_P_P_ZW__
          size Zm U lt Pg Zn
          ne Pd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x24#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b011#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (1#1 : (BitVec 1)))))) : Bool) : Bool), 1283, (do
        let size :=
          (BitVec.slice
            __opcode 22 2)
        let Zm :=
          (BitVec.slice
            __opcode 16 5)
        let U :=
          (BitVec.slice
            __opcode 15 1)
        let lt :=
          (BitVec.slice
            __opcode 13 1)
        let Pg :=
          (BitVec.slice
            __opcode 10 3)
        let Zn :=
          (BitVec.slice
            __opcode 5 5)
        let ne :=
          (BitVec.slice
            __opcode 4 1)
        let Pd :=
          (BitVec.slice
            __opcode 0 4)
        (decode_CMPLE_P_P_ZW__
          size Zm U lt Pg
          Zn ne Pd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x24#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b101#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1)))))) : Bool) : Bool), 1284, (do
        let size :=
          (BitVec.slice
            __opcode
            22 2)
        let Zm :=
          (BitVec.slice
            __opcode
            16 5)
        let Pg :=
          (BitVec.slice
            __opcode
            10 3)
        let Zn :=
          (BitVec.slice
            __opcode 5
            5)
        let ne :=
          (BitVec.slice
            __opcode 4
            1)
        let Pd :=
          (BitVec.slice
            __opcode 0
            4)
        (decode_CMPEQ_P_P_ZZ__
          size Zm Pg
          Zn ne Pd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x24#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b101#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (1#1 : (BitVec 1)))))) : Bool) : Bool), 1285, (do
        let size :=
          (BitVec.slice
            __opcode
            22 2)
        let Zm :=
          (BitVec.slice
            __opcode
            16 5)
        let Pg :=
          (BitVec.slice
            __opcode
            10 3)
        let Zn :=
          (BitVec.slice
            __opcode
            5 5)
        let ne :=
          (BitVec.slice
            __opcode
            4 1)
        let Pd :=
          (BitVec.slice
            __opcode
            0 4)
        (decode_CMPNE_P_P_ZZ__
          size Zm
          Pg Zn ne
          Pd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x24#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b100#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1)))))) : Bool) : Bool), 1286, (do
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
        let ne :=
          (BitVec.slice
            __opcode
            4
            1)
        let Pd :=
          (BitVec.slice
            __opcode
            0
            4)
        (decode_CMPGE_P_P_ZZ__
          size
          Zm
          Pg
          Zn
          ne
          Pd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x24#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b100#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (1#1 : (BitVec 1)))))) : Bool) : Bool), 1287, (do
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
        let ne :=
          (BitVec.slice
            __opcode
            4
            1)
        let Pd :=
          (BitVec.slice
            __opcode
            0
            4)
        (decode_CMPGT_P_P_ZZ__
          size
          Zm
          Pg
          Zn
          ne
          Pd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x24#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b000#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1)))))) : Bool) : Bool), 1288, (do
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
        let ne :=
          (BitVec.slice
            __opcode
            4
            1)
        let Pd :=
          (BitVec.slice
            __opcode
            0
            4)
        (decode_CMPHS_P_P_ZZ__
          size
          Zm
          Pg
          Zn
          ne
          Pd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x24#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b000#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (1#1 : (BitVec 1)))))) : Bool) : Bool), 1289, (do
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
        let ne :=
          (BitVec.slice
            __opcode
            4
            1)
        let Pd :=
          (BitVec.slice
            __opcode
            0
            4)
        (decode_CMPHI_P_P_ZZ__
          size
          Zm
          Pg
          Zn
          ne
          Pd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x25#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 13) (Sail.BitVec.extractLsb __opcode 21 9)) == (0b1011011000100#13 : (BitVec 13)))) : Bool) : Bool), 1290, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let D :=
          (BitVec.slice
            __opcode
            16
            1)
        let Pm :=
          (BitVec.slice
            __opcode
            5
            4)
        let Rdn :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_DECP_R_P_R__
          size
          D
          Pm
          Rdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x25#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 13) (Sail.BitVec.extractLsb __opcode 21 9)) == (0b1011001000100#13 : (BitVec 13)))) : Bool) : Bool), 1291, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let D :=
          (BitVec.slice
            __opcode
            16
            1)
        let Pm :=
          (BitVec.slice
            __opcode
            5
            4)
        let Rdn :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_INCP_R_P_R__
          size
          D
          Pm
          Rdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x25#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 13) (Sail.BitVec.extractLsb __opcode 21 9)) == (0b1010011000100#13 : (BitVec 13)))) : Bool) : Bool), 1292, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let D :=
          (BitVec.slice
            __opcode
            17
            1)
        let U :=
          (BitVec.slice
            __opcode
            16
            1)
        let sf :=
          (BitVec.slice
            __opcode
            10
            1)
        let Pm :=
          (BitVec.slice
            __opcode
            5
            4)
        let Rdn :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_UQINCP_R_P_R_UW
          size
          D
          U
          sf
          Pm
          Rdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x25#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 13) (Sail.BitVec.extractLsb __opcode 21 9)) == (0b1010001000100#13 : (BitVec 13)))) : Bool) : Bool), 1293, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let D :=
          (BitVec.slice
            __opcode
            17
            1)
        let U :=
          (BitVec.slice
            __opcode
            16
            1)
        let sf :=
          (BitVec.slice
            __opcode
            10
            1)
        let Pm :=
          (BitVec.slice
            __opcode
            5
            4)
        let Rdn :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_SQINCP_R_P_R_SX
          size
          D
          U
          sf
          Pm
          Rdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x25#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 13) (Sail.BitVec.extractLsb __opcode 21 9)) == (0b1010011000110#13 : (BitVec 13)))) : Bool) : Bool), 1294, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let D :=
          (BitVec.slice
            __opcode
            17
            1)
        let U :=
          (BitVec.slice
            __opcode
            16
            1)
        let sf :=
          (BitVec.slice
            __opcode
            10
            1)
        let Pm :=
          (BitVec.slice
            __opcode
            5
            4)
        let Rdn :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_UQINCP_R_P_R_X
          size
          D
          U
          sf
          Pm
          Rdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x25#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 13) (Sail.BitVec.extractLsb __opcode 21 9)) == (0b1010001000110#13 : (BitVec 13)))) : Bool) : Bool), 1295, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let D :=
          (BitVec.slice
            __opcode
            17
            1)
        let U :=
          (BitVec.slice
            __opcode
            16
            1)
        let sf :=
          (BitVec.slice
            __opcode
            10
            1)
        let Pm :=
          (BitVec.slice
            __opcode
            5
            4)
        let Rdn :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_SQINCP_R_P_R_X
          size
          D
          U
          sf
          Pm
          Rdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x25#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 13) (Sail.BitVec.extractLsb __opcode 21 9)) == (0b1010111000100#13 : (BitVec 13)))) : Bool) : Bool), 1296, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let D :=
          (BitVec.slice
            __opcode
            17
            1)
        let U :=
          (BitVec.slice
            __opcode
            16
            1)
        let sf :=
          (BitVec.slice
            __opcode
            10
            1)
        let Pm :=
          (BitVec.slice
            __opcode
            5
            4)
        let Rdn :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_UQDECP_R_P_R_UW
          size
          D
          U
          sf
          Pm
          Rdn)
        (pure false))⟩ ]

end
end IsaWitness.Std.Cycle.RegistryV2.Model
