/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Site
public import ArmFull.Fn.M1420

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.exception

def sVESeg2Sites (real : Type) [SailReal real] (__opcode : BitVec 32) : List (Site Bool) := [
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x65#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000001#6 : (BitVec 6))))) : Bool) : Bool), 1132, (do
        let size := (BitVec.slice __opcode 22 2)
        let Zm := (BitVec.slice __opcode 16 5)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_FSUB_Z_ZZ__ (real := real) size Zm Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x65#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000011#6 : (BitVec 6))))) : Bool) : Bool), 1133, (do
        let size := (BitVec.slice __opcode 22 2)
        let Zm := (BitVec.slice __opcode 16 5)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_FTSMUL_Z_ZZ__ (real := real) size Zm Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x65#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000110#6 : (BitVec 6))))) : Bool) : Bool), 1134, (do
        let size := (BitVec.slice __opcode 22 2)
        let Zm := (BitVec.slice __opcode 16 5)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_FRECPS_Z_ZZ__ (real := real) size Zm Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x65#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000111#6 : (BitVec 6))))) : Bool) : Bool), 1135, (do
        let size := (BitVec.slice __opcode 22 2)
        let Zm := (BitVec.slice __opcode 16 5)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_FRSQRTS_Z_ZZ__ (real := real) size Zm Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b101100#6 : (BitVec 6))))) : Bool) : Bool), 1136, (do
        let size := (BitVec.slice __opcode 22 2)
        let Zm := (BitVec.slice __opcode 16 5)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_FTSSEL_Z_ZZ__ (real := real) size Zm Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0x82E#12 : (BitVec 12)))) : Bool) : Bool), 1137, (do
        let size := (BitVec.slice __opcode 22 2)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_FEXPA_Z_Z__ size Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x65#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 21 19)) == (0b010#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b100000#6 : (BitVec 6))))) : Bool) : Bool), 1138, (do
        let size := (BitVec.slice __opcode 22 2)
        let imm3 := (BitVec.slice __opcode 16 3)
        let Zm := (BitVec.slice __opcode 5 5)
        let Zdn := (BitVec.slice __opcode 0 5)
        (decode_FTMAD_Z_ZZI__ (real := real) size imm3 Zm Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x64#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 5) (Sail.BitVec.extractLsb __opcode 21 17)) == (0b00000#5 : (BitVec 5))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b100#3 : (BitVec 3))))) : Bool) : Bool), 1139, (do
        let size := (BitVec.slice __opcode 22 2)
        let rot := (BitVec.slice __opcode 16 1)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zm := (BitVec.slice __opcode 5 5)
        let Zdn := (BitVec.slice __opcode 0 5)
        (decode_FCADD_Z_P_ZZ__ (real := real) size rot Pg Zm Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x64#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 1140, (do
        let size := (BitVec.slice __opcode 22 2)
        let Zm := (BitVec.slice __opcode 16 5)
        let rot := (BitVec.slice __opcode 13 2)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zda := (BitVec.slice __opcode 0 5)
        (decode_FCMLA_Z_P_ZZZ__ (real := real) size Zm rot Pg Zn Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01100100101#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0x1#4 : (BitVec 4)))) : Bool) : Bool), 1141, (do
        let size := (BitVec.slice __opcode 22 2)
        let i2 := (BitVec.slice __opcode 19 2)
        let Zm := (BitVec.slice __opcode 16 3)
        let rot := (BitVec.slice __opcode 10 2)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zda := (BitVec.slice __opcode 0 5)
        (decode_FCMLA_Z_ZZZi_H (real := real) size i2 Zm rot Zn Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01100100111#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0x1#4 : (BitVec 4)))) : Bool) : Bool), 1142, (do
        let size := (BitVec.slice __opcode 22 2)
        let i1 := (BitVec.slice __opcode 20 1)
        let Zm := (BitVec.slice __opcode 16 4)
        let rot := (BitVec.slice __opcode 10 2)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zda := (BitVec.slice __opcode 0 5)
        (decode_FCMLA_Z_ZZZi_S (real := real) size i1 Zm rot Zn Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b011001000#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001000#6 : (BitVec 6))))) : Bool) : Bool), 1143, (do
        let i3h := (BitVec.slice __opcode 22 1)
        let i3l := (BitVec.slice __opcode 19 2)
        let Zm := (BitVec.slice __opcode 16 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_FMUL_Z_ZZi_H (real := real) i3h i3l Zm Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b011001000#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000000#6 : (BitVec 6))))) : Bool) : Bool), 1144, (do
        let i3h := (BitVec.slice __opcode 22 1)
        let i3l := (BitVec.slice __opcode 19 2)
        let Zm := (BitVec.slice __opcode 16 3)
        let op := (BitVec.slice __opcode 10 1)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zda := (BitVec.slice __opcode 0 5)
        (decode_FMLA_Z_ZZZi_H (real := real) i3h i3l Zm op Zn Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b011001000#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000001#6 : (BitVec 6))))) : Bool) : Bool), 1145, (do
        let i3h := (BitVec.slice __opcode 22 1)
        let i3l := (BitVec.slice __opcode 19 2)
        let Zm := (BitVec.slice __opcode 16 3)
        let op := (BitVec.slice __opcode 10 1)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zda := (BitVec.slice __opcode 0 5)
        (decode_FMLS_Z_ZZZi_H (real := real) i3h i3l Zm op Zn Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01100100101#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001000#6 : (BitVec 6)))) : Bool) : Bool), 1146, (do
        let size :=
          (BitVec.slice __opcode 22 2)
        let i2 := (BitVec.slice __opcode 19 2)
        let Zm := (BitVec.slice __opcode 16 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_FMUL_Z_ZZi_S (real := real) size i2 Zm Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01100100101#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000000#6 : (BitVec 6)))) : Bool) : Bool), 1147, (do
        let size :=
          (BitVec.slice __opcode 22 2)
        let i2 :=
          (BitVec.slice __opcode 19 2)
        let Zm :=
          (BitVec.slice __opcode 16 3)
        let op :=
          (BitVec.slice __opcode 10 1)
        let Zn :=
          (BitVec.slice __opcode 5 5)
        let Zda :=
          (BitVec.slice __opcode 0 5)
        (decode_FMLA_Z_ZZZi_S (real := real) size i2 Zm
          op Zn Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01100100101#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000001#6 : (BitVec 6)))) : Bool) : Bool), 1148, (do
        let size :=
          (BitVec.slice __opcode 22 2)
        let i2 :=
          (BitVec.slice __opcode 19 2)
        let Zm :=
          (BitVec.slice __opcode 16 3)
        let op :=
          (BitVec.slice __opcode 10 1)
        let Zn :=
          (BitVec.slice __opcode 5 5)
        let Zda :=
          (BitVec.slice __opcode 0 5)
        (decode_FMLS_Z_ZZZi_S (real := real) size i2
          Zm op Zn Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01100100111#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001000#6 : (BitVec 6)))) : Bool) : Bool), 1149, (do
        let size :=
          (BitVec.slice __opcode
            22 2)
        let i1 :=
          (BitVec.slice __opcode
            20 1)
        let Zm :=
          (BitVec.slice __opcode
            16 4)
        let Zn :=
          (BitVec.slice __opcode 5
            5)
        let Zd :=
          (BitVec.slice __opcode 0
            5)
        (decode_FMUL_Z_ZZi_D (real := real) size
          i1 Zm Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01100100111#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000000#6 : (BitVec 6)))) : Bool) : Bool), 1150, (do
        let size :=
          (BitVec.slice
            __opcode 22 2)
        let i1 :=
          (BitVec.slice
            __opcode 20 1)
        let Zm :=
          (BitVec.slice
            __opcode 16 4)
        let op :=
          (BitVec.slice
            __opcode 10 1)
        let Zn :=
          (BitVec.slice
            __opcode 5 5)
        let Zda :=
          (BitVec.slice
            __opcode 0 5)
        (decode_FMLA_Z_ZZZi_D (real := real)
          size i1 Zm op Zn Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01100100111#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000001#6 : (BitVec 6)))) : Bool) : Bool), 1151, (do
        let size :=
          (BitVec.slice
            __opcode 22 2)
        let i1 :=
          (BitVec.slice
            __opcode 20 1)
        let Zm :=
          (BitVec.slice
            __opcode 16 4)
        let op :=
          (BitVec.slice
            __opcode 10 1)
        let Zn :=
          (BitVec.slice
            __opcode 5 5)
        let Zda :=
          (BitVec.slice
            __opcode 0 5)
        (decode_FMLS_Z_ZZZi_D (real := real)
          size i1 Zm op Zn
          Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x64#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b010000100#9 : (BitVec 9)))) : Bool) : Bool), 1152, (do
        let size :=
          (BitVec.slice
            __opcode
            22 2)
        let Pg :=
          (BitVec.slice
            __opcode
            10 3)
        let Zm :=
          (BitVec.slice
            __opcode 5
            5)
        let Zdn :=
          (BitVec.slice
            __opcode 0
            5)
        (decode_FADDP_Z_P_ZZ__ (real := real)
          size Pg Zm
          Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x64#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b010100100#9 : (BitVec 9)))) : Bool) : Bool), 1153, (do
        let size :=
          (BitVec.slice
            __opcode
            22 2)
        let Pg :=
          (BitVec.slice
            __opcode
            10 3)
        let Zm :=
          (BitVec.slice
            __opcode
            5 5)
        let Zdn :=
          (BitVec.slice
            __opcode
            0 5)
        (decode_FMAXNMP_Z_P_ZZ__ (real := real)
          size Pg
          Zm Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x64#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b010110100#9 : (BitVec 9)))) : Bool) : Bool), 1154, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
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
        (decode_FMAXP_Z_P_ZZ__ (real := real)
          size
          Pg
          Zm
          Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x64#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b010101100#9 : (BitVec 9)))) : Bool) : Bool), 1155, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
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
        (decode_FMINNMP_Z_P_ZZ__ (real := real)
          size
          Pg
          Zm
          Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x64#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b010111100#9 : (BitVec 9)))) : Bool) : Bool), 1156, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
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
        (decode_FMINP_Z_P_ZZ__ (real := real)
          size
          Pg
          Zm
          Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01100100101#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b100000#6 : (BitVec 6)))) : Bool) : Bool), 1157, (do
        let o2 :=
          (BitVec.slice
            __opcode
            22
            1)
        let Zm :=
          (BitVec.slice
            __opcode
            16
            5)
        let op :=
          (BitVec.slice
            __opcode
            13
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
        let Zda :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_FMLALB_Z_ZZZ__ (real := real)
          o2
          Zm
          op
          T
          Zn
          Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01100100101#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b100001#6 : (BitVec 6)))) : Bool) : Bool), 1158, (do
        let o2 :=
          (BitVec.slice
            __opcode
            22
            1)
        let Zm :=
          (BitVec.slice
            __opcode
            16
            5)
        let op :=
          (BitVec.slice
            __opcode
            13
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
        let Zda :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_FMLALT_Z_ZZZ__ (real := real)
          o2
          Zm
          op
          T
          Zn
          Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01100100101#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b101000#6 : (BitVec 6)))) : Bool) : Bool), 1159, (do
        let o2 :=
          (BitVec.slice
            __opcode
            22
            1)
        let Zm :=
          (BitVec.slice
            __opcode
            16
            5)
        let op :=
          (BitVec.slice
            __opcode
            13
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
        let Zda :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_FMLSLB_Z_ZZZ__ (real := real)
          o2
          Zm
          op
          T
          Zn
          Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01100100101#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b101001#6 : (BitVec 6)))) : Bool) : Bool), 1160, (do
        let o2 :=
          (BitVec.slice
            __opcode
            22
            1)
        let Zm :=
          (BitVec.slice
            __opcode
            16
            5)
        let op :=
          (BitVec.slice
            __opcode
            13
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
        let Zda :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_FMLSLT_Z_ZZZ__ (real := real)
          o2
          Zm
          op
          T
          Zn
          Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01100100101#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0x4#4 : (BitVec 4))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 10 10)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 1161, (do
        let o2 :=
          (BitVec.slice
            __opcode
            22
            1)
        let i3h :=
          (BitVec.slice
            __opcode
            19
            2)
        let Zm :=
          (BitVec.slice
            __opcode
            16
            3)
        let op :=
          (BitVec.slice
            __opcode
            13
            1)
        let i3l :=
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
        let Zda :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_FMLALB_Z_ZZZi_S (real := real)
          o2
          i3h
          Zm
          op
          i3l
          T
          Zn
          Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01100100101#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0x4#4 : (BitVec 4))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 10 10)) == (1#1 : (BitVec 1))))) : Bool) : Bool), 1162, (do
        let o2 :=
          (BitVec.slice
            __opcode
            22
            1)
        let i3h :=
          (BitVec.slice
            __opcode
            19
            2)
        let Zm :=
          (BitVec.slice
            __opcode
            16
            3)
        let op :=
          (BitVec.slice
            __opcode
            13
            1)
        let i3l :=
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
        let Zda :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_FMLALT_Z_ZZZi_S (real := real)
          o2
          i3h
          Zm
          op
          i3l
          T
          Zn
          Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01100100101#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0x6#4 : (BitVec 4))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 10 10)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 1163, (do
        let o2 :=
          (BitVec.slice
            __opcode
            22
            1)
        let i3h :=
          (BitVec.slice
            __opcode
            19
            2)
        let Zm :=
          (BitVec.slice
            __opcode
            16
            3)
        let op :=
          (BitVec.slice
            __opcode
            13
            1)
        let i3l :=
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
        let Zda :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_FMLSLB_Z_ZZZi_S (real := real)
          o2
          i3h
          Zm
          op
          i3l
          T
          Zn
          Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01100100101#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0x6#4 : (BitVec 4))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 10 10)) == (1#1 : (BitVec 1))))) : Bool) : Bool), 1164, (do
        let o2 :=
          (BitVec.slice
            __opcode
            22
            1)
        let i3h :=
          (BitVec.slice
            __opcode
            19
            2)
        let Zm :=
          (BitVec.slice
            __opcode
            16
            3)
        let op :=
          (BitVec.slice
            __opcode
            13
            1)
        let i3l :=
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
        let Zda :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_FMLSLT_Z_ZZZi_S (real := real)
          o2
          i3h
          Zm
          op
          i3l
          T
          Zn
          Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01100100111#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b100000#6 : (BitVec 6)))) : Bool) : Bool), 1165, (do
        let o2 :=
          (BitVec.slice
            __opcode
            22
            1)
        let Zm :=
          (BitVec.slice
            __opcode
            16
            5)
        let op :=
          (BitVec.slice
            __opcode
            13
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
        let Zda :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_BFMLALB_Z_ZZZ__ (real := real)
          o2
          Zm
          op
          T
          Zn
          Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01100100111#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b100001#6 : (BitVec 6)))) : Bool) : Bool), 1166, (do
        let o2 :=
          (BitVec.slice
            __opcode
            22
            1)
        let Zm :=
          (BitVec.slice
            __opcode
            16
            5)
        let op :=
          (BitVec.slice
            __opcode
            13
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
        let Zda :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_BFMLALT_Z_ZZZ__ (real := real)
          o2
          Zm
          op
          T
          Zn
          Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01100100111#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b101000#6 : (BitVec 6)))) : Bool) : Bool), 1167, (do
        let o2 :=
          (BitVec.slice
            __opcode
            22
            1)
        let Zm :=
          (BitVec.slice
            __opcode
            16
            5)
        let op :=
          (BitVec.slice
            __opcode
            13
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
        let Zda :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_BFMLSLB_Z_ZZZ__ (real := real)
          o2
          Zm
          op
          T
          Zn
          Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01100100111#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b101001#6 : (BitVec 6)))) : Bool) : Bool), 1168, (do
        let o2 :=
          (BitVec.slice
            __opcode
            22
            1)
        let Zm :=
          (BitVec.slice
            __opcode
            16
            5)
        let op :=
          (BitVec.slice
            __opcode
            13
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
        let Zda :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_BFMLSLT_Z_ZZZ__ (real := real)
          o2
          Zm
          op
          T
          Zn
          Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01100100111#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0x4#4 : (BitVec 4))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 10 10)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 1169, (do
        let o2 :=
          (BitVec.slice
            __opcode
            22
            1)
        let i3h :=
          (BitVec.slice
            __opcode
            19
            2)
        let Zm :=
          (BitVec.slice
            __opcode
            16
            3)
        let op :=
          (BitVec.slice
            __opcode
            13
            1)
        let i3l :=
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
        let Zda :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_BFMLALB_Z_ZZZi__ (real := real)
          o2
          i3h
          Zm
          op
          i3l
          T
          Zn
          Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01100100111#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0x4#4 : (BitVec 4))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 10 10)) == (1#1 : (BitVec 1))))) : Bool) : Bool), 1170, (do
        let o2 :=
          (BitVec.slice
            __opcode
            22
            1)
        let i3h :=
          (BitVec.slice
            __opcode
            19
            2)
        let Zm :=
          (BitVec.slice
            __opcode
            16
            3)
        let op :=
          (BitVec.slice
            __opcode
            13
            1)
        let i3l :=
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
        let Zda :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_BFMLALT_Z_ZZZi__ (real := real)
          o2
          i3h
          Zm
          op
          i3l
          T
          Zn
          Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01100100111#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0x6#4 : (BitVec 4))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 10 10)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 1171, (do
        let o2 :=
          (BitVec.slice
            __opcode
            22
            1)
        let i3h :=
          (BitVec.slice
            __opcode
            19
            2)
        let Zm :=
          (BitVec.slice
            __opcode
            16
            3)
        let op :=
          (BitVec.slice
            __opcode
            13
            1)
        let i3l :=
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
        let Zda :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_BFMLSLB_Z_ZZZi__ (real := real)
          o2
          i3h
          Zm
          op
          i3l
          T
          Zn
          Zda)
        (pure false))⟩ ]

end
end IsaWitness.Std.Cycle.RegistryV2.Model
