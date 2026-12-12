/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Site
public import ArmFull.Fn.M1546

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.exception

def sVESeg1Sites (real : Type) [SailReal real] (__opcode : BitVec 32) : List (Site Bool) := [
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x65#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b000011101#9 : (BitVec 9)))) : Bool) : Bool), 1088, (do
        let size := (BitVec.slice __opcode 22 2)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_FRINTZ_Z_P_Z__ (real := real) size Pg Zn Zd)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 19) (Sail.BitVec.extractLsb __opcode 31 13)) == (0b0110010111010101101#19 : (BitVec 19))) : Bool) : Bool), 1089, (do
        let int_U := (BitVec.slice __opcode 16 1)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_UCVTF_Z_P_Z_X2S (real := real) int_U Pg Zn Zd)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 19) (Sail.BitVec.extractLsb __opcode 31 13)) == (0b0110010111010111101#19 : (BitVec 19))) : Bool) : Bool), 1090, (do
        let int_U := (BitVec.slice __opcode 16 1)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_UCVTF_Z_P_Z_X2D (real := real) int_U Pg Zn Zd)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 19) (Sail.BitVec.extractLsb __opcode 31 13)) == (0b0110010110010101101#19 : (BitVec 19))) : Bool) : Bool), 1091, (do
        let int_U := (BitVec.slice __opcode 16 1)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_UCVTF_Z_P_Z_W2S (real := real) int_U Pg Zn Zd)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 19) (Sail.BitVec.extractLsb __opcode 31 13)) == (0b0110010111010001101#19 : (BitVec 19))) : Bool) : Bool), 1092, (do
        let int_U := (BitVec.slice __opcode 16 1)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_UCVTF_Z_P_Z_W2D (real := real) int_U Pg Zn Zd)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 19) (Sail.BitVec.extractLsb __opcode 31 13)) == (0b0110010111010100101#19 : (BitVec 19))) : Bool) : Bool), 1093, (do
        let int_U := (BitVec.slice __opcode 16 1)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_SCVTF_Z_P_Z_X2S (real := real) int_U Pg Zn Zd)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 19) (Sail.BitVec.extractLsb __opcode 31 13)) == (0b0110010111010110101#19 : (BitVec 19))) : Bool) : Bool), 1094, (do
        let int_U := (BitVec.slice __opcode 16 1)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_SCVTF_Z_P_Z_X2D (real := real) int_U Pg Zn Zd)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 19) (Sail.BitVec.extractLsb __opcode 31 13)) == (0b0110010110010100101#19 : (BitVec 19))) : Bool) : Bool), 1095, (do
        let int_U := (BitVec.slice __opcode 16 1)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_SCVTF_Z_P_Z_W2S (real := real) int_U Pg Zn Zd)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 19) (Sail.BitVec.extractLsb __opcode 31 13)) == (0b0110010111010000101#19 : (BitVec 19))) : Bool) : Bool), 1096, (do
        let int_U := (BitVec.slice __opcode 16 1)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_SCVTF_Z_P_Z_W2D (real := real) int_U Pg Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x65#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b001000100#9 : (BitVec 9)))) : Bool) : Bool), 1097, (do
        let size := (BitVec.slice __opcode 22 2)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zm := (BitVec.slice __opcode 5 5)
        let Zdn := (BitVec.slice __opcode 0 5)
        (decode_FABD_Z_P_ZZ__ (real := real) size Pg Zm Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x65#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b000000100#9 : (BitVec 9)))) : Bool) : Bool), 1098, (do
        let size := (BitVec.slice __opcode 22 2)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zm := (BitVec.slice __opcode 5 5)
        let Zdn := (BitVec.slice __opcode 0 5)
        (decode_FADD_Z_P_ZZ__ (real := real) size Pg Zm Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x65#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b001101100#9 : (BitVec 9)))) : Bool) : Bool), 1099, (do
        let size := (BitVec.slice __opcode 22 2)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zm := (BitVec.slice __opcode 5 5)
        let Zdn := (BitVec.slice __opcode 0 5)
        (decode_FDIV_Z_P_ZZ__ (real := real) size Pg Zm Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x65#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b001100100#9 : (BitVec 9)))) : Bool) : Bool), 1100, (do
        let size := (BitVec.slice __opcode 22 2)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zm := (BitVec.slice __opcode 5 5)
        let Zdn := (BitVec.slice __opcode 0 5)
        (decode_FDIVR_Z_P_ZZ__ (real := real) size Pg Zm Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x65#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b000100100#9 : (BitVec 9)))) : Bool) : Bool), 1101, (do
        let size := (BitVec.slice __opcode 22 2)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zm := (BitVec.slice __opcode 5 5)
        let Zdn := (BitVec.slice __opcode 0 5)
        (decode_FMAXNM_Z_P_ZZ__ (real := real) size Pg Zm Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x65#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b000101100#9 : (BitVec 9)))) : Bool) : Bool), 1102, (do
        let size :=
          (BitVec.slice __opcode 22 2)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zm := (BitVec.slice __opcode 5 5)
        let Zdn := (BitVec.slice __opcode 0 5)
        (decode_FMINNM_Z_P_ZZ__ (real := real) size Pg Zm Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x65#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b000110100#9 : (BitVec 9)))) : Bool) : Bool), 1103, (do
        let size :=
          (BitVec.slice __opcode 22 2)
        let Pg :=
          (BitVec.slice __opcode 10 3)
        let Zm :=
          (BitVec.slice __opcode 5 5)
        let Zdn :=
          (BitVec.slice __opcode 0 5)
        (decode_FMAX_Z_P_ZZ__ (real := real) size Pg Zm
          Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x65#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b000111100#9 : (BitVec 9)))) : Bool) : Bool), 1104, (do
        let size :=
          (BitVec.slice __opcode 22 2)
        let Pg :=
          (BitVec.slice __opcode 10 3)
        let Zm :=
          (BitVec.slice __opcode 5 5)
        let Zdn :=
          (BitVec.slice __opcode 0 5)
        (decode_FMIN_Z_P_ZZ__ (real := real) size Pg
          Zm Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x65#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b000010100#9 : (BitVec 9)))) : Bool) : Bool), 1105, (do
        let size :=
          (BitVec.slice __opcode
            22 2)
        let Pg :=
          (BitVec.slice __opcode
            10 3)
        let Zm :=
          (BitVec.slice __opcode 5
            5)
        let Zdn :=
          (BitVec.slice __opcode 0
            5)
        (decode_FMUL_Z_P_ZZ__ (real := real) size
          Pg Zm Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x65#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b001010100#9 : (BitVec 9)))) : Bool) : Bool), 1106, (do
        let size :=
          (BitVec.slice
            __opcode 22 2)
        let Pg :=
          (BitVec.slice
            __opcode 10 3)
        let Zm :=
          (BitVec.slice
            __opcode 5 5)
        let Zdn :=
          (BitVec.slice
            __opcode 0 5)
        (decode_FMULX_Z_P_ZZ__ (real := real)
          size Pg Zm Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x65#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b001001100#9 : (BitVec 9)))) : Bool) : Bool), 1107, (do
        let size :=
          (BitVec.slice
            __opcode 22 2)
        let Pg :=
          (BitVec.slice
            __opcode 10 3)
        let Zm :=
          (BitVec.slice
            __opcode 5 5)
        let Zdn :=
          (BitVec.slice
            __opcode 0 5)
        (decode_FSCALE_Z_P_ZZ__ (real := real)
          size Pg Zm Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x65#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b000001100#9 : (BitVec 9)))) : Bool) : Bool), 1108, (do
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
        (decode_FSUB_Z_P_ZZ__ (real := real)
          size Pg Zm
          Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x65#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b000011100#9 : (BitVec 9)))) : Bool) : Bool), 1109, (do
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
        (decode_FSUBR_Z_P_ZZ__ (real := real)
          size Pg
          Zm Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x65#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b000000001#9 : (BitVec 9)))) : Bool) : Bool), 1110, (do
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
        let Zn :=
          (BitVec.slice
            __opcode
            5
            5)
        let Vd :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_FADDV_V_P_Z__ (real := real)
          size
          Pg
          Zn
          Vd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x65#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b000100001#9 : (BitVec 9)))) : Bool) : Bool), 1111, (do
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
        let Zn :=
          (BitVec.slice
            __opcode
            5
            5)
        let Vd :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_FMAXNMV_V_P_Z__ (real := real)
          size
          Pg
          Zn
          Vd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x65#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b000101001#9 : (BitVec 9)))) : Bool) : Bool), 1112, (do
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
        let Zn :=
          (BitVec.slice
            __opcode
            5
            5)
        let Vd :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_FMINNMV_V_P_Z__ (real := real)
          size
          Pg
          Zn
          Vd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x65#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b000110001#9 : (BitVec 9)))) : Bool) : Bool), 1113, (do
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
        let Zn :=
          (BitVec.slice
            __opcode
            5
            5)
        let Vd :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_FMAXV_V_P_Z__ (real := real)
          size
          Pg
          Zn
          Vd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x65#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b000111001#9 : (BitVec 9)))) : Bool) : Bool), 1114, (do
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
        let Zn :=
          (BitVec.slice
            __opcode
            5
            5)
        let Vd :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_FMINV_V_P_Z__ (real := real)
          size
          Pg
          Zn
          Vd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x65#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b110#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (1#1 : (BitVec 1)))))) : Bool) : Bool), 1115, (do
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
        let Pd :=
          (BitVec.slice
            __opcode
            0
            4)
        (decode_FACGE_P_P_ZZ__ (real := real)
          size
          Zm
          Pg
          Zn
          Pd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x65#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b111#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (1#1 : (BitVec 1)))))) : Bool) : Bool), 1116, (do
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
        let Pd :=
          (BitVec.slice
            __opcode
            0
            4)
        (decode_FACGT_P_P_ZZ__ (real := real)
          size
          Zm
          Pg
          Zn
          Pd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x65#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b110#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1)))))) : Bool) : Bool), 1117, (do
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
        let Pd :=
          (BitVec.slice
            __opcode
            0
            4)
        (decode_FCMUO_P_P_ZZ__ (real := real)
          size
          Zm
          Pg
          Zn
          Pd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x65#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b010#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1)))))) : Bool) : Bool), 1118, (do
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
        let cmph :=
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
        let cmpl :=
          (BitVec.slice
            __opcode
            4
            1)
        let Pd :=
          (BitVec.slice
            __opcode
            0
            4)
        (decode_FCMGE_P_P_ZZ__ (real := real)
          size
          Zm
          cmph
          Pg
          Zn
          cmpl
          Pd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x65#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b010#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (1#1 : (BitVec 1)))))) : Bool) : Bool), 1119, (do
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
        let cmph :=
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
        let cmpl :=
          (BitVec.slice
            __opcode
            4
            1)
        let Pd :=
          (BitVec.slice
            __opcode
            0
            4)
        (decode_FCMGT_P_P_ZZ__ (real := real)
          size
          Zm
          cmph
          Pg
          Zn
          cmpl
          Pd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x65#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b011#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1)))))) : Bool) : Bool), 1120, (do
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
        let cmph :=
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
        let cmpl :=
          (BitVec.slice
            __opcode
            4
            1)
        let Pd :=
          (BitVec.slice
            __opcode
            0
            4)
        (decode_FCMEQ_P_P_ZZ__ (real := real)
          size
          Zm
          cmph
          Pg
          Zn
          cmpl
          Pd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x65#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b011#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (1#1 : (BitVec 1)))))) : Bool) : Bool), 1121, (do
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
        let cmph :=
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
        let cmpl :=
          (BitVec.slice
            __opcode
            4
            1)
        let Pd :=
          (BitVec.slice
            __opcode
            0
            4)
        (decode_FCMNE_P_P_ZZ__ (real := real)
          size
          Zm
          cmph
          Pg
          Zn
          cmpl
          Pd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x65#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b000#3 : (BitVec 3))))) : Bool) : Bool), 1122, (do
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
        let N :=
          (BitVec.slice
            __opcode
            14
            1)
        let op :=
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
        let Zda :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_FMLA_Z_P_ZZZ__ (real := real)
          size
          Zm
          N
          op
          Pg
          Zn
          Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x65#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b001#3 : (BitVec 3))))) : Bool) : Bool), 1123, (do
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
        let N :=
          (BitVec.slice
            __opcode
            14
            1)
        let op :=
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
        let Zda :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_FMLS_Z_P_ZZZ__ (real := real)
          size
          Zm
          N
          op
          Pg
          Zn
          Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x65#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b010#3 : (BitVec 3))))) : Bool) : Bool), 1124, (do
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
        let N :=
          (BitVec.slice
            __opcode
            14
            1)
        let op :=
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
        let Zda :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_FNMLA_Z_P_ZZZ__ (real := real)
          size
          Zm
          N
          op
          Pg
          Zn
          Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x65#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b011#3 : (BitVec 3))))) : Bool) : Bool), 1125, (do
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
        let N :=
          (BitVec.slice
            __opcode
            14
            1)
        let op :=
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
        let Zda :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_FNMLS_Z_P_ZZZ__ (real := real)
          size
          Zm
          N
          op
          Pg
          Zn
          Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x65#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b100#3 : (BitVec 3))))) : Bool) : Bool), 1126, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let Za :=
          (BitVec.slice
            __opcode
            16
            5)
        let N :=
          (BitVec.slice
            __opcode
            14
            1)
        let op :=
          (BitVec.slice
            __opcode
            13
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
        (decode_FMAD_Z_P_ZZZ__ (real := real)
          size
          Za
          N
          op
          Pg
          Zm
          Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x65#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b101#3 : (BitVec 3))))) : Bool) : Bool), 1127, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let Za :=
          (BitVec.slice
            __opcode
            16
            5)
        let N :=
          (BitVec.slice
            __opcode
            14
            1)
        let op :=
          (BitVec.slice
            __opcode
            13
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
        (decode_FMSB_Z_P_ZZZ__ (real := real)
          size
          Za
          N
          op
          Pg
          Zm
          Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x65#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b110#3 : (BitVec 3))))) : Bool) : Bool), 1128, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let Za :=
          (BitVec.slice
            __opcode
            16
            5)
        let N :=
          (BitVec.slice
            __opcode
            14
            1)
        let op :=
          (BitVec.slice
            __opcode
            13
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
        (decode_FNMAD_Z_P_ZZZ__ (real := real)
          size
          Za
          N
          op
          Pg
          Zm
          Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x65#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b111#3 : (BitVec 3))))) : Bool) : Bool), 1129, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let Za :=
          (BitVec.slice
            __opcode
            16
            5)
        let N :=
          (BitVec.slice
            __opcode
            14
            1)
        let op :=
          (BitVec.slice
            __opcode
            13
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
        (decode_FNMSB_Z_P_ZZZ__ (real := real)
          size
          Za
          N
          op
          Pg
          Zm
          Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x65#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000000#6 : (BitVec 6))))) : Bool) : Bool), 1130, (do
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
        (decode_FADD_Z_ZZ__ (real := real)
          size
          Zm
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x65#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000010#6 : (BitVec 6))))) : Bool) : Bool), 1131, (do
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
        (decode_FMUL_Z_ZZ__ (real := real)
          size
          Zm
          Zn
          Zd)
        (pure false))⟩ ]

end
end IsaWitness.Std.Cycle.RegistryV2.Model
