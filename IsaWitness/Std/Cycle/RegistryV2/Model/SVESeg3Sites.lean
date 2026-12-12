/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Site
public import ArmFull.Fn.M1492

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.exception

def sVESeg3Sites (real : Type) [SailReal real] (__opcode : BitVec 32) : List (Site Bool) := [
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01100100111#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0x6#4 : (BitVec 4))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 10 10)) == (1#1 : (BitVec 1))))) : Bool) : Bool), 1172, (do
        let o2 := (BitVec.slice __opcode 22 1)
        let i3h := (BitVec.slice __opcode 19 2)
        let Zm := (BitVec.slice __opcode 16 3)
        let op := (BitVec.slice __opcode 13 1)
        let i3l := (BitVec.slice __opcode 11 1)
        let T := (BitVec.slice __opcode 10 1)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zda := (BitVec.slice __opcode 0 5)
        (decode_BFMLSLT_Z_ZZZi__ (real := real) o2 i3h Zm op i3l T Zn Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01100100011#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b100000#6 : (BitVec 6)))) : Bool) : Bool), 1173, (do
        let Zm := (BitVec.slice __opcode 16 5)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zda := (BitVec.slice __opcode 0 5)
        (decode_BFDOT_Z_ZZZ__ (real := real) Zm Zn Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01100100011#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b010000#6 : (BitVec 6)))) : Bool) : Bool), 1174, (do
        let i2 := (BitVec.slice __opcode 19 2)
        let Zm := (BitVec.slice __opcode 16 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zda := (BitVec.slice __opcode 0 5)
        (decode_BFDOT_Z_ZZZi__ (real := real) i2 Zm Zn Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01100100001#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b100000#6 : (BitVec 6)))) : Bool) : Bool), 1175, (do
        let Zm := (BitVec.slice __opcode 16 5)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zda := (BitVec.slice __opcode 0 5)
        (decode_FDOT_Z_ZZZ__ (real := real) Zm Zn Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01100100001#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b010000#6 : (BitVec 6)))) : Bool) : Bool), 1176, (do
        let i2 := (BitVec.slice __opcode 19 2)
        let Zm := (BitVec.slice __opcode 16 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zda := (BitVec.slice __opcode 0 5)
        (decode_FDOT_Z_ZZZi__ (real := real) i2 Zm Zn Zda)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 19) (Sail.BitVec.extractLsb __opcode 31 13)) == (0b0110010110001010101#19 : (BitVec 19))) : Bool) : Bool), 1177, (do
        let Pg := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_BFCVT_Z_P_Z_S2BF (real := real) Pg Zn Zd)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 19) (Sail.BitVec.extractLsb __opcode 31 13)) == (0b0110010010001010101#19 : (BitVec 19))) : Bool) : Bool), 1178, (do
        let Pg := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_BFCVTNT_Z_P_Z_S2BF (real := real) Pg Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01100100101#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111001#6 : (BitVec 6)))) : Bool) : Bool), 1179, (do
        let Zm := (BitVec.slice __opcode 16 5)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zda := (BitVec.slice __opcode 0 5)
        (decode_FMMLA_Z_ZZZ_S (real := real) Zm Zn Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01100100111#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111001#6 : (BitVec 6)))) : Bool) : Bool), 1180, (do
        let Zm := (BitVec.slice __opcode 16 5)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zda := (BitVec.slice __opcode 0 5)
        (decode_FMMLA_Z_ZZZ_D (real := real) Zm Zn Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01100100011#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111001#6 : (BitVec 6)))) : Bool) : Bool), 1181, (do
        let Zm := (BitVec.slice __opcode 16 5)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zda := (BitVec.slice __opcode 0 5)
        (decode_BFMMLA_Z_ZZZ__ (real := real) Zm Zn Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 13) (Sail.BitVec.extractLsb __opcode 31 19)) == (0b0110010100011#13 : (BitVec 13))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 16 13)) == (0x5#4 : (BitVec 4)))) : Bool) : Bool), 1182, (do
        let size := (BitVec.slice __opcode 17 2)
        let U := (BitVec.slice __opcode 16 1)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_FLOGB_Z_P_Z__ (real := real) size U Pg Zn Zd)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 19) (Sail.BitVec.extractLsb __opcode 31 13)) == (0b0110010011001010101#19 : (BitVec 19))) : Bool) : Bool), 1183, (do
        let Pg := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_FCVTNT_Z_P_Z_D2S (real := real) Pg Zn Zd)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 19) (Sail.BitVec.extractLsb __opcode 31 13)) == (0b0110010010001000101#19 : (BitVec 19))) : Bool) : Bool), 1184, (do
        let Pg := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_FCVTNT_Z_P_Z_S2H (real := real) Pg Zn Zd)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 19) (Sail.BitVec.extractLsb __opcode 31 13)) == (0b0110010011001011101#19 : (BitVec 19))) : Bool) : Bool), 1185, (do
        let Pg := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_FCVTLT_Z_P_Z_S2D (real := real) Pg Zn Zd)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 19) (Sail.BitVec.extractLsb __opcode 31 13)) == (0b0110010010001001101#19 : (BitVec 19))) : Bool) : Bool), 1186, (do
        let Pg := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zd := (BitVec.slice __opcode 0 5)
        (decode_FCVTLT_Z_P_Z_H2S (real := real) Pg Zn Zd)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 19) (Sail.BitVec.extractLsb __opcode 31 13)) == (0b0110010100001010101#19 : (BitVec 19))) : Bool) : Bool), 1187, (do
        let Pg :=
          (BitVec.slice __opcode 10 3)
        let Zn :=
          (BitVec.slice __opcode 5 5)
        let Zd :=
          (BitVec.slice __opcode 0 5)
        (decode_FCVTX_Z_P_Z_D2S (real := real) Pg Zn Zd)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 19) (Sail.BitVec.extractLsb __opcode 31 13)) == (0b0110010000001010101#19 : (BitVec 19))) : Bool) : Bool), 1188, (do
        let Pg :=
          (BitVec.slice __opcode 10 3)
        let Zn :=
          (BitVec.slice __opcode 5 5)
        let Zd :=
          (BitVec.slice __opcode 0 5)
        (decode_FCVTXNT_Z_P_Z_D2S (real := real) Pg
          Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x64#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001001#6 : (BitVec 6))))) : Bool) : Bool), 1189, (do
        let size :=
          (BitVec.slice __opcode
            22 2)
        let Zm :=
          (BitVec.slice __opcode
            16 5)
        let Zn :=
          (BitVec.slice __opcode 5
            5)
        let Zd :=
          (BitVec.slice __opcode 0
            5)
        (decode_FCLAMP_Z_ZZ__ (real := real) size
          Zm Zn Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x64#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b010000101#9 : (BitVec 9)))) : Bool) : Bool), 1190, (do
        let size :=
          (BitVec.slice
            __opcode 22 2)
        let Pg :=
          (BitVec.slice
            __opcode 10 3)
        let Zn :=
          (BitVec.slice
            __opcode 5 5)
        let Vd :=
          (BitVec.slice
            __opcode 0 5)
        (decode_FADDQV_Z_P_Z__ (real := real)
          size Pg Zn Vd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x64#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b010100101#9 : (BitVec 9)))) : Bool) : Bool), 1191, (do
        let size :=
          (BitVec.slice
            __opcode 22 2)
        let Pg :=
          (BitVec.slice
            __opcode 10 3)
        let Zn :=
          (BitVec.slice
            __opcode 5 5)
        let Vd :=
          (BitVec.slice
            __opcode 0 5)
        (decode_FMAXNMQV_Z_P_Z__ (real := real)
          size Pg Zn Vd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x64#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b010101101#9 : (BitVec 9)))) : Bool) : Bool), 1192, (do
        let size :=
          (BitVec.slice
            __opcode
            22 2)
        let Pg :=
          (BitVec.slice
            __opcode
            10 3)
        let Zn :=
          (BitVec.slice
            __opcode 5
            5)
        let Vd :=
          (BitVec.slice
            __opcode 0
            5)
        (decode_FMINNMQV_Z_P_Z__ (real := real)
          size Pg Zn
          Vd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x64#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b010110101#9 : (BitVec 9)))) : Bool) : Bool), 1193, (do
        let size :=
          (BitVec.slice
            __opcode
            22 2)
        let Pg :=
          (BitVec.slice
            __opcode
            10 3)
        let Zn :=
          (BitVec.slice
            __opcode
            5 5)
        let Vd :=
          (BitVec.slice
            __opcode
            0 5)
        (decode_FMAXQV_Z_P_Z__ (real := real)
          size Pg
          Zn Vd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x64#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b010111101#9 : (BitVec 9)))) : Bool) : Bool), 1194, (do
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
        (decode_FMINQV_Z_P_Z__ (real := real)
          size
          Pg
          Zn
          Vd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01100101000#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000000#6 : (BitVec 6)))) : Bool) : Bool), 1195, (do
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
        (decode_BFADD_Z_ZZ__ (real := real)
          size
          Zm
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01100101000#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000010#6 : (BitVec 6)))) : Bool) : Bool), 1196, (do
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
        (decode_BFMUL_Z_ZZ__ (real := real)
          size
          Zm
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01100101000#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000001#6 : (BitVec 6)))) : Bool) : Bool), 1197, (do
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
        (decode_BFSUB_Z_ZZ__ (real := real)
          size
          Zm
          Zn
          Zd)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 19) (Sail.BitVec.extractLsb __opcode 31 13)) == (0b0110010100000000100#19 : (BitVec 19))) : Bool) : Bool), 1198, (do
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
        (decode_BFADD_Z_P_ZZ__ (real := real)
          size
          Pg
          Zm
          Zdn)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 19) (Sail.BitVec.extractLsb __opcode 31 13)) == (0b0110010100000010100#19 : (BitVec 19))) : Bool) : Bool), 1199, (do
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
        (decode_BFMUL_Z_P_ZZ__ (real := real)
          size
          Pg
          Zm
          Zdn)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 19) (Sail.BitVec.extractLsb __opcode 31 13)) == (0b0110010100000001100#19 : (BitVec 19))) : Bool) : Bool), 1200, (do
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
        (decode_BFSUB_Z_P_ZZ__ (real := real)
          size
          Pg
          Zm
          Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01100101001#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b000#3 : (BitVec 3)))) : Bool) : Bool), 1201, (do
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
        (decode_BFMLA_Z_P_ZZZ__ (real := real)
          size
          Zm
          op
          Pg
          Zn
          Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01100101001#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b001#3 : (BitVec 3)))) : Bool) : Bool), 1202, (do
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
        (decode_BFMLS_Z_P_ZZZ__ (real := real)
          size
          Zm
          op
          Pg
          Zn
          Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b011001000#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000010#6 : (BitVec 6))))) : Bool) : Bool), 1203, (do
        let i3h :=
          (BitVec.slice
            __opcode
            22
            1)
        let i3l :=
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
        (decode_BFMLA_Z_ZZZi_H (real := real)
          i3h
          i3l
          Zm
          op
          Zn
          Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b011001000#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000011#6 : (BitVec 6))))) : Bool) : Bool), 1204, (do
        let i3h :=
          (BitVec.slice
            __opcode
            22
            1)
        let i3l :=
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
        (decode_BFMLS_Z_ZZZi_H (real := real)
          i3h
          i3l
          Zm
          op
          Zn
          Zda)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b011001000#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001010#6 : (BitVec 6))))) : Bool) : Bool), 1205, (do
        let i3h :=
          (BitVec.slice
            __opcode
            22
            1)
        let i3l :=
          (BitVec.slice
            __opcode
            19
            2)
        let Zm :=
          (BitVec.slice
            __opcode
            16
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
        (decode_BFMUL_Z_ZZi_H (real := real)
          i3h
          i3l
          Zm
          Zn
          Zd)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 19) (Sail.BitVec.extractLsb __opcode 31 13)) == (0b0110010100000100100#19 : (BitVec 19))) : Bool) : Bool), 1206, (do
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
        (decode_BFMAXNM_Z_P_ZZ__ (real := real)
          size
          Pg
          Zm
          Zdn)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 19) (Sail.BitVec.extractLsb __opcode 31 13)) == (0b0110010100000101100#19 : (BitVec 19))) : Bool) : Bool), 1207, (do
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
        (decode_BFMINNM_Z_P_ZZ__ (real := real)
          size
          Pg
          Zm
          Zdn)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 19) (Sail.BitVec.extractLsb __opcode 31 13)) == (0b0110010100000110100#19 : (BitVec 19))) : Bool) : Bool), 1208, (do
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
        (decode_BFMAX_Z_P_ZZ__ (real := real)
          size
          Pg
          Zm
          Zdn)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 19) (Sail.BitVec.extractLsb __opcode 31 13)) == (0b0110010100000111100#19 : (BitVec 19))) : Bool) : Bool), 1209, (do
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
        (decode_BFMIN_Z_P_ZZ__ (real := real)
          size
          Pg
          Zm
          Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01100100001#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001001#6 : (BitVec 6)))) : Bool) : Bool), 1210, (do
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
        (decode_BFCLAMP_Z_ZZ__ (real := real)
          size
          Zm
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b00000100011#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0xA#4 : (BitVec 4)))) : Bool) : Bool), 1211, (do
        let Zm :=
          (BitVec.slice
            __opcode
            16
            5)
        let msz :=
          (BitVec.slice
            __opcode
            10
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
        (decode_ADR_Z_AZ_D_u32_scaled
          Zm
          msz
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b00000100001#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0xA#4 : (BitVec 4)))) : Bool) : Bool), 1212, (do
        let Zm :=
          (BitVec.slice
            __opcode
            16
            5)
        let msz :=
          (BitVec.slice
            __opcode
            10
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
        (decode_ADR_Z_AZ_D_s32_scaled
          Zm
          msz
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b000001001#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0xA#4 : (BitVec 4))))) : Bool) : Bool), 1213, (do
        let sz :=
          (BitVec.slice
            __opcode
            22
            1)
        let Zm :=
          (BitVec.slice
            __opcode
            16
            5)
        let msz :=
          (BitVec.slice
            __opcode
            10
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
        (decode_ADR_Z_AZ_SD_same_scaled
          sz
          Zm
          msz
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x25#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 21 14)) == (0x83#8 : (BitVec 8)))) : Bool) : Bool), 1214, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let sh :=
          (BitVec.slice
            __opcode
            13
            1)
        let imm8 :=
          (BitVec.slice
            __opcode
            5
            8)
        let Zdn :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_ADD_Z_ZI__
          size
          sh
          imm8
          Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x25#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 21 14)) == (0x87#8 : (BitVec 8)))) : Bool) : Bool), 1215, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let sh :=
          (BitVec.slice
            __opcode
            13
            1)
        let imm8 :=
          (BitVec.slice
            __opcode
            5
            8)
        let Zdn :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_SUB_Z_ZI__
          size
          sh
          imm8
          Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x25#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 21 14)) == (0x8F#8 : (BitVec 8)))) : Bool) : Bool), 1216, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let sh :=
          (BitVec.slice
            __opcode
            13
            1)
        let imm8 :=
          (BitVec.slice
            __opcode
            5
            8)
        let Zdn :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_SUBR_Z_ZI__
          size
          sh
          imm8
          Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x25#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b110000110#9 : (BitVec 9)))) : Bool) : Bool), 1217, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let imm8 :=
          (BitVec.slice
            __opcode
            5
            8)
        let Zdn :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_MUL_Z_ZI__
          size
          imm8
          Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x25#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b101001110#9 : (BitVec 9)))) : Bool) : Bool), 1218, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let U :=
          (BitVec.slice
            __opcode
            16
            1)
        let imm8 :=
          (BitVec.slice
            __opcode
            5
            8)
        let Zdn :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_UMAX_Z_ZI__
          size
          U
          imm8
          Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x25#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b101000110#9 : (BitVec 9)))) : Bool) : Bool), 1219, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let U :=
          (BitVec.slice
            __opcode
            16
            1)
        let imm8 :=
          (BitVec.slice
            __opcode
            5
            8)
        let Zdn :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_SMAX_Z_ZI__
          size
          U
          imm8
          Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x25#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b101011110#9 : (BitVec 9)))) : Bool) : Bool), 1220, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let U :=
          (BitVec.slice
            __opcode
            16
            1)
        let imm8 :=
          (BitVec.slice
            __opcode
            5
            8)
        let Zdn :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_UMIN_Z_ZI__
          size
          U
          imm8
          Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x25#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b101010110#9 : (BitVec 9)))) : Bool) : Bool), 1221, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let U :=
          (BitVec.slice
            __opcode
            16
            1)
        let imm8 :=
          (BitVec.slice
            __opcode
            5
            8)
        let Zdn :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_SMIN_Z_ZI__
          size
          U
          imm8
          Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b00000100011#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 5) (Sail.BitVec.extractLsb __opcode 15 11)) == (0b01010#5 : (BitVec 5)))) : Bool) : Bool), 1222, (do
        let Rn :=
          (BitVec.slice
            __opcode
            16
            5)
        let imm6 :=
          (BitVec.slice
            __opcode
            5
            6)
        let Rd :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_ADDPL_R_RI__
          Rn
          imm6
          Rd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b00000100001#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 5) (Sail.BitVec.extractLsb __opcode 15 11)) == (0b01010#5 : (BitVec 5)))) : Bool) : Bool), 1223, (do
        let Rn :=
          (BitVec.slice
            __opcode
            16
            5)
        let imm6 :=
          (BitVec.slice
            __opcode
            5
            6)
        let Rd :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_ADDVL_R_RI__
          Rn
          imm6
          Rd)
        (pure false))⟩ ]

end
end IsaWitness.Std.Cycle.RegistryV2.Model
