/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Site
public import ArmFull.Fn.M1327

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.exception

def sVESeg0Sites (real : Type) [SailReal real] (__opcode : BitVec 32) : List (Site Bool) := [
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x65#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b011000100#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 9 6)) == (0x0#4 : (BitVec 4))))) : Bool) : Bool), 1037, (do
        let size := (BitVec.slice __opcode 22 2)
        let Pg := (BitVec.slice __opcode 10 3)
        let i1 := (BitVec.slice __opcode 5 1)
        let Zdn := (BitVec.slice __opcode 0 5)
        (decode_FADD_Z_P_ZS__ (real := real) size Pg i1 Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x65#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b011001100#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 9 6)) == (0x0#4 : (BitVec 4))))) : Bool) : Bool), 1038, (do
        let size := (BitVec.slice __opcode 22 2)
        let Pg := (BitVec.slice __opcode 10 3)
        let i1 := (BitVec.slice __opcode 5 1)
        let Zdn := (BitVec.slice __opcode 0 5)
        (decode_FSUB_Z_P_ZS__ (real := real) size Pg i1 Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x65#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b011010100#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 9 6)) == (0x0#4 : (BitVec 4))))) : Bool) : Bool), 1039, (do
        let size := (BitVec.slice __opcode 22 2)
        let Pg := (BitVec.slice __opcode 10 3)
        let i1 := (BitVec.slice __opcode 5 1)
        let Zdn := (BitVec.slice __opcode 0 5)
        (decode_FMUL_Z_P_ZS__ (real := real) size Pg i1 Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x65#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b011011100#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 9 6)) == (0x0#4 : (BitVec 4))))) : Bool) : Bool), 1040, (do
        let size := (BitVec.slice __opcode 22 2)
        let Pg := (BitVec.slice __opcode 10 3)
        let i1 := (BitVec.slice __opcode 5 1)
        let Zdn := (BitVec.slice __opcode 0 5)
        (decode_FSUBR_Z_P_ZS__ (real := real) size Pg i1 Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x65#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b011100100#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 9 6)) == (0x0#4 : (BitVec 4))))) : Bool) : Bool), 1041, (do
        let size := (BitVec.slice __opcode 22 2)
        let Pg := (BitVec.slice __opcode 10 3)
        let i1 := (BitVec.slice __opcode 5 1)
        let Zdn := (BitVec.slice __opcode 0 5)
        (decode_FMAXNM_Z_P_ZS__ (real := real) size Pg i1 Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x65#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b011101100#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 9 6)) == (0x0#4 : (BitVec 4))))) : Bool) : Bool), 1042, (do
        let size := (BitVec.slice __opcode 22 2)
        let Pg := (BitVec.slice __opcode 10 3)
        let i1 := (BitVec.slice __opcode 5 1)
        let Zdn := (BitVec.slice __opcode 0 5)
        (decode_FMINNM_Z_P_ZS__ (real := real) size Pg i1 Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x65#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b011110100#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 9 6)) == (0x0#4 : (BitVec 4))))) : Bool) : Bool), 1043, (do
        let size := (BitVec.slice __opcode 22 2)
        let Pg := (BitVec.slice __opcode 10 3)
        let i1 := (BitVec.slice __opcode 5 1)
        let Zdn := (BitVec.slice __opcode 0 5)
        (decode_FMAX_Z_P_ZS__ (real := real) size Pg i1 Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x65#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b011111100#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 9 6)) == (0x0#4 : (BitVec 4))))) : Bool) : Bool), 1044, (do
        let size := (BitVec.slice __opcode 22 2)
        let Pg := (BitVec.slice __opcode 10 3)
        let i1 := (BitVec.slice __opcode 5 1)
        let Zdn := (BitVec.slice __opcode 0 5)
        (decode_FMIN_Z_P_ZS__ (real := real) size Pg i1 Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x65#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b010000001#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 1045, (do
        let size := (BitVec.slice __opcode 22 2)
        let eq := (BitVec.slice __opcode 17 1)
        let lt := (BitVec.slice __opcode 16 1)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let ne := (BitVec.slice __opcode 4 1)
        let Pd := (BitVec.slice __opcode 0 4)
        (decode_FCMGE_P_P_Z0__ (real := real) size eq lt Pg Zn ne Pd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x65#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b010000001#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (1#1 : (BitVec 1))))) : Bool) : Bool), 1046, (do
        let size := (BitVec.slice __opcode 22 2)
        let eq := (BitVec.slice __opcode 17 1)
        let lt := (BitVec.slice __opcode 16 1)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let ne := (BitVec.slice __opcode 4 1)
        let Pd := (BitVec.slice __opcode 0 4)
        (decode_FCMGT_P_P_Z0__ (real := real) size eq lt Pg Zn ne Pd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x65#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b010001001#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 1047, (do
        let size := (BitVec.slice __opcode 22 2)
        let eq := (BitVec.slice __opcode 17 1)
        let lt := (BitVec.slice __opcode 16 1)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let ne := (BitVec.slice __opcode 4 1)
        let Pd := (BitVec.slice __opcode 0 4)
        (decode_FCMLT_P_P_Z0__ (real := real) size eq lt Pg Zn ne Pd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x65#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b010001001#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (1#1 : (BitVec 1))))) : Bool) : Bool), 1048, (do
        let size := (BitVec.slice __opcode 22 2)
        let eq := (BitVec.slice __opcode 17 1)
        let lt := (BitVec.slice __opcode 16 1)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let ne := (BitVec.slice __opcode 4 1)
        let Pd := (BitVec.slice __opcode 0 4)
        (decode_FCMLE_P_P_Z0__ (real := real) size eq lt Pg Zn ne Pd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x65#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b010010001#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 1049, (do
        let size := (BitVec.slice __opcode 22 2)
        let eq := (BitVec.slice __opcode 17 1)
        let lt := (BitVec.slice __opcode 16 1)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let ne := (BitVec.slice __opcode 4 1)
        let Pd := (BitVec.slice __opcode 0 4)
        (decode_FCMEQ_P_P_Z0__ (real := real) size eq lt Pg Zn ne Pd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x65#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b010011001#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 1050, (do
        let size := (BitVec.slice __opcode 22 2)
        let eq := (BitVec.slice __opcode 17 1)
        let lt := (BitVec.slice __opcode 16 1)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let ne := (BitVec.slice __opcode 4 1)
        let Pd := (BitVec.slice __opcode 0 4)
        (decode_FCMNE_P_P_Z0__ (real := real) size eq lt Pg Zn ne
          Pd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x65#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b011000001#9 : (BitVec 9)))) : Bool) : Bool), 1051, (do
        let size :=
          (BitVec.slice __opcode 22 2)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zm := (BitVec.slice __opcode 5 5)
        let Vdn := (BitVec.slice __opcode 0 5)
        (decode_FADDA_V_P_Z__ (real := real) size Pg Zm Vdn)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 19) (Sail.BitVec.extractLsb __opcode 31 13)) == (0b0110010111011111101#19 : (BitVec 19))) : Bool) : Bool), 1052, (do
        let int_U :=
          (BitVec.slice __opcode 16 1)
        let Pg :=
          (BitVec.slice __opcode 10 3)
        let Zn :=
          (BitVec.slice __opcode 5 5)
        let Zd :=
          (BitVec.slice __opcode 0 5)
        (decode_FCVTZU_Z_P_Z_D2X (real := real) int_U Pg
          Zn Zd)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 19) (Sail.BitVec.extractLsb __opcode 31 13)) == (0b0110010111011001101#19 : (BitVec 19))) : Bool) : Bool), 1053, (do
        let int_U :=
          (BitVec.slice __opcode 16 1)
        let Pg :=
          (BitVec.slice __opcode 10 3)
        let Zn :=
          (BitVec.slice __opcode 5 5)
        let Zd :=
          (BitVec.slice __opcode 0 5)
        (decode_FCVTZU_Z_P_Z_D2W (real := real) int_U
          Pg Zn Zd)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 19) (Sail.BitVec.extractLsb __opcode 31 13)) == (0b0110010110011101101#19 : (BitVec 19))) : Bool) : Bool), 1054, (do
        let int_U :=
          (BitVec.slice __opcode
            16 1)
        let Pg :=
          (BitVec.slice __opcode
            10 3)
        let Zn :=
          (BitVec.slice __opcode 5
            5)
        let Zd :=
          (BitVec.slice __opcode 0
            5)
        (decode_FCVTZU_Z_P_Z_S2W (real := real)
          int_U Pg Zn Zd)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 19) (Sail.BitVec.extractLsb __opcode 31 13)) == (0b0110010111011101101#19 : (BitVec 19))) : Bool) : Bool), 1055, (do
        let int_U :=
          (BitVec.slice
            __opcode 16 1)
        let Pg :=
          (BitVec.slice
            __opcode 10 3)
        let Zn :=
          (BitVec.slice
            __opcode 5 5)
        let Zd :=
          (BitVec.slice
            __opcode 0 5)
        (decode_FCVTZU_Z_P_Z_S2X (real := real)
          int_U Pg Zn Zd)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 19) (Sail.BitVec.extractLsb __opcode 31 13)) == (0b0110010111011110101#19 : (BitVec 19))) : Bool) : Bool), 1056, (do
        let int_U :=
          (BitVec.slice
            __opcode 16 1)
        let Pg :=
          (BitVec.slice
            __opcode 10 3)
        let Zn :=
          (BitVec.slice
            __opcode 5 5)
        let Zd :=
          (BitVec.slice
            __opcode 0 5)
        (decode_FCVTZS_Z_P_Z_D2X (real := real)
          int_U Pg Zn Zd)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 19) (Sail.BitVec.extractLsb __opcode 31 13)) == (0b0110010111011000101#19 : (BitVec 19))) : Bool) : Bool), 1057, (do
        let int_U :=
          (BitVec.slice
            __opcode
            16 1)
        let Pg :=
          (BitVec.slice
            __opcode
            10 3)
        let Zn :=
          (BitVec.slice
            __opcode 5
            5)
        let Zd :=
          (BitVec.slice
            __opcode 0
            5)
        (decode_FCVTZS_Z_P_Z_D2W (real := real)
          int_U Pg Zn
          Zd)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 19) (Sail.BitVec.extractLsb __opcode 31 13)) == (0b0110010110011100101#19 : (BitVec 19))) : Bool) : Bool), 1058, (do
        let int_U :=
          (BitVec.slice
            __opcode
            16 1)
        let Pg :=
          (BitVec.slice
            __opcode
            10 3)
        let Zn :=
          (BitVec.slice
            __opcode
            5 5)
        let Zd :=
          (BitVec.slice
            __opcode
            0 5)
        (decode_FCVTZS_Z_P_Z_S2W (real := real)
          int_U Pg
          Zn Zd)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 19) (Sail.BitVec.extractLsb __opcode 31 13)) == (0b0110010111011100101#19 : (BitVec 19))) : Bool) : Bool), 1059, (do
        let int_U :=
          (BitVec.slice
            __opcode
            16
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
        let Zd :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_FCVTZS_Z_P_Z_S2X (real := real)
          int_U
          Pg
          Zn
          Zd)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 19) (Sail.BitVec.extractLsb __opcode 31 13)) == (0b0110010101011010101#19 : (BitVec 19))) : Bool) : Bool), 1060, (do
        let int_U :=
          (BitVec.slice
            __opcode
            16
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
        let Zd :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_FCVTZS_Z_P_Z_FP162H (real := real)
          int_U
          Pg
          Zn
          Zd)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 19) (Sail.BitVec.extractLsb __opcode 31 13)) == (0b0110010101011100101#19 : (BitVec 19))) : Bool) : Bool), 1061, (do
        let int_U :=
          (BitVec.slice
            __opcode
            16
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
        let Zd :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_FCVTZS_Z_P_Z_FP162W (real := real)
          int_U
          Pg
          Zn
          Zd)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 19) (Sail.BitVec.extractLsb __opcode 31 13)) == (0b0110010101011110101#19 : (BitVec 19))) : Bool) : Bool), 1062, (do
        let int_U :=
          (BitVec.slice
            __opcode
            16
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
        let Zd :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_FCVTZS_Z_P_Z_FP162X (real := real)
          int_U
          Pg
          Zn
          Zd)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 19) (Sail.BitVec.extractLsb __opcode 31 13)) == (0b0110010101011011101#19 : (BitVec 19))) : Bool) : Bool), 1063, (do
        let int_U :=
          (BitVec.slice
            __opcode
            16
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
        let Zd :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_FCVTZU_Z_P_Z_FP162H (real := real)
          int_U
          Pg
          Zn
          Zd)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 19) (Sail.BitVec.extractLsb __opcode 31 13)) == (0b0110010101011101101#19 : (BitVec 19))) : Bool) : Bool), 1064, (do
        let int_U :=
          (BitVec.slice
            __opcode
            16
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
        let Zd :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_FCVTZU_Z_P_Z_FP162W (real := real)
          int_U
          Pg
          Zn
          Zd)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 19) (Sail.BitVec.extractLsb __opcode 31 13)) == (0b0110010101011111101#19 : (BitVec 19))) : Bool) : Bool), 1065, (do
        let int_U :=
          (BitVec.slice
            __opcode
            16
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
        let Zd :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_FCVTZU_Z_P_Z_FP162X (real := real)
          int_U
          Pg
          Zn
          Zd)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 19) (Sail.BitVec.extractLsb __opcode 31 13)) == (0b0110010101010010101#19 : (BitVec 19))) : Bool) : Bool), 1066, (do
        let int_U :=
          (BitVec.slice
            __opcode
            16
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
        let Zd :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_SCVTF_Z_P_Z_H2FP16 (real := real)
          int_U
          Pg
          Zn
          Zd)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 19) (Sail.BitVec.extractLsb __opcode 31 13)) == (0b0110010101010100101#19 : (BitVec 19))) : Bool) : Bool), 1067, (do
        let int_U :=
          (BitVec.slice
            __opcode
            16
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
        let Zd :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_SCVTF_Z_P_Z_W2FP16 (real := real)
          int_U
          Pg
          Zn
          Zd)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 19) (Sail.BitVec.extractLsb __opcode 31 13)) == (0b0110010101010110101#19 : (BitVec 19))) : Bool) : Bool), 1068, (do
        let int_U :=
          (BitVec.slice
            __opcode
            16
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
        let Zd :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_SCVTF_Z_P_Z_X2FP16 (real := real)
          int_U
          Pg
          Zn
          Zd)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 19) (Sail.BitVec.extractLsb __opcode 31 13)) == (0b0110010101010011101#19 : (BitVec 19))) : Bool) : Bool), 1069, (do
        let int_U :=
          (BitVec.slice
            __opcode
            16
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
        let Zd :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_UCVTF_Z_P_Z_H2FP16 (real := real)
          int_U
          Pg
          Zn
          Zd)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 19) (Sail.BitVec.extractLsb __opcode 31 13)) == (0b0110010101010101101#19 : (BitVec 19))) : Bool) : Bool), 1070, (do
        let int_U :=
          (BitVec.slice
            __opcode
            16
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
        let Zd :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_UCVTF_Z_P_Z_W2FP16 (real := real)
          int_U
          Pg
          Zn
          Zd)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 19) (Sail.BitVec.extractLsb __opcode 31 13)) == (0b0110010101010111101#19 : (BitVec 19))) : Bool) : Bool), 1071, (do
        let int_U :=
          (BitVec.slice
            __opcode
            16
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
        let Zd :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_UCVTF_Z_P_Z_X2FP16 (real := real)
          int_U
          Pg
          Zn
          Zd)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 19) (Sail.BitVec.extractLsb __opcode 31 13)) == (0b0110010111001010101#19 : (BitVec 19))) : Bool) : Bool), 1072, (do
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
        let Zd :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_FCVT_Z_P_Z_D2S (real := real)
          Pg
          Zn
          Zd)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 19) (Sail.BitVec.extractLsb __opcode 31 13)) == (0b0110010111001000101#19 : (BitVec 19))) : Bool) : Bool), 1073, (do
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
        let Zd :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_FCVT_Z_P_Z_D2H (real := real)
          Pg
          Zn
          Zd)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 19) (Sail.BitVec.extractLsb __opcode 31 13)) == (0b0110010111001011101#19 : (BitVec 19))) : Bool) : Bool), 1074, (do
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
        let Zd :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_FCVT_Z_P_Z_S2D (real := real)
          Pg
          Zn
          Zd)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 19) (Sail.BitVec.extractLsb __opcode 31 13)) == (0b0110010111001001101#19 : (BitVec 19))) : Bool) : Bool), 1075, (do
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
        let Zd :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_FCVT_Z_P_Z_H2D (real := real)
          Pg
          Zn
          Zd)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 19) (Sail.BitVec.extractLsb __opcode 31 13)) == (0b0110010110001001101#19 : (BitVec 19))) : Bool) : Bool), 1076, (do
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
        let Zd :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_FCVT_Z_P_Z_H2S (real := real)
          Pg
          Zn
          Zd)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 19) (Sail.BitVec.extractLsb __opcode 31 13)) == (0b0110010110001000101#19 : (BitVec 19))) : Bool) : Bool), 1077, (do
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
        let Zd :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_FCVT_Z_P_Z_S2H (real := real)
          Pg
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x65#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0x38C#12 : (BitVec 12)))) : Bool) : Bool), 1078, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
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
        (decode_FRECPE_Z_Z__ (real := real)
          size
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x65#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0x3CC#12 : (BitVec 12)))) : Bool) : Bool), 1079, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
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
        (decode_FRSQRTE_Z_Z__ (real := real)
          size
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x65#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b001100101#9 : (BitVec 9)))) : Bool) : Bool), 1080, (do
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
        let Zd :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_FRECPX_Z_P_Z__ (real := real)
          size
          Pg
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x65#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b001101101#9 : (BitVec 9)))) : Bool) : Bool), 1081, (do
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
        let Zd :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_FSQRT_Z_P_Z__ (real := real)
          size
          Pg
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x65#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b000100101#9 : (BitVec 9)))) : Bool) : Bool), 1082, (do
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
        let Zd :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_FRINTA_Z_P_Z__ (real := real)
          size
          Pg
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x65#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b000111101#9 : (BitVec 9)))) : Bool) : Bool), 1083, (do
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
        let Zd :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_FRINTI_Z_P_Z__ (real := real)
          size
          Pg
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x65#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b000010101#9 : (BitVec 9)))) : Bool) : Bool), 1084, (do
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
        let Zd :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_FRINTM_Z_P_Z__ (real := real)
          size
          Pg
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x65#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b000000101#9 : (BitVec 9)))) : Bool) : Bool), 1085, (do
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
        let Zd :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_FRINTN_Z_P_Z__ (real := real)
          size
          Pg
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x65#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b000001101#9 : (BitVec 9)))) : Bool) : Bool), 1086, (do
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
        let Zd :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_FRINTP_Z_P_Z__ (real := real)
          size
          Pg
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x65#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b000110101#9 : (BitVec 9)))) : Bool) : Bool), 1087, (do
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
        let Zd :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_FRINTX_Z_P_Z__ (real := real)
          size
          Pg
          Zn
          Zd)
        (pure false))⟩ ]

end
end IsaWitness.Std.Cycle.RegistryV2.Model
