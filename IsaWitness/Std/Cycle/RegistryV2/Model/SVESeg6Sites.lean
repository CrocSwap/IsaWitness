/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Site
public import ArmFull.Fn.M1084

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.exception

def sVESeg6Sites (__opcode : BitVec 32) : List (Site Bool) := [
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x25#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 13) (Sail.BitVec.extractLsb __opcode 21 9)) == (0b1010101000100#13 : (BitVec 13)))) : Bool) : Bool), 1297, (do
        let size := (BitVec.slice __opcode 22 2)
        let D := (BitVec.slice __opcode 17 1)
        let U := (BitVec.slice __opcode 16 1)
        let sf := (BitVec.slice __opcode 10 1)
        let Pm := (BitVec.slice __opcode 5 4)
        let Rdn := (BitVec.slice __opcode 0 5)
        (decode_SQDECP_R_P_R_SX size D U sf Pm Rdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x25#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 13) (Sail.BitVec.extractLsb __opcode 21 9)) == (0b1010111000110#13 : (BitVec 13)))) : Bool) : Bool), 1298, (do
        let size := (BitVec.slice __opcode 22 2)
        let D := (BitVec.slice __opcode 17 1)
        let U := (BitVec.slice __opcode 16 1)
        let sf := (BitVec.slice __opcode 10 1)
        let Pm := (BitVec.slice __opcode 5 4)
        let Rdn := (BitVec.slice __opcode 0 5)
        (decode_UQDECP_R_P_R_X size D U sf Pm Rdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x25#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 13) (Sail.BitVec.extractLsb __opcode 21 9)) == (0b1010101000110#13 : (BitVec 13)))) : Bool) : Bool), 1299, (do
        let size := (BitVec.slice __opcode 22 2)
        let D := (BitVec.slice __opcode 17 1)
        let U := (BitVec.slice __opcode 16 1)
        let sf := (BitVec.slice __opcode 10 1)
        let Pm := (BitVec.slice __opcode 5 4)
        let Rdn := (BitVec.slice __opcode 0 5)
        (decode_SQDECP_R_P_R_X size D U sf Pm Rdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x25#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 13) (Sail.BitVec.extractLsb __opcode 21 9)) == (0b1011011000000#13 : (BitVec 13)))) : Bool) : Bool), 1300, (do
        let size := (BitVec.slice __opcode 22 2)
        let D := (BitVec.slice __opcode 16 1)
        let Pm := (BitVec.slice __opcode 5 4)
        let Zdn := (BitVec.slice __opcode 0 5)
        (decode_DECP_Z_P_Z__ size D Pm Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x25#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 13) (Sail.BitVec.extractLsb __opcode 21 9)) == (0b1011001000000#13 : (BitVec 13)))) : Bool) : Bool), 1301, (do
        let size := (BitVec.slice __opcode 22 2)
        let D := (BitVec.slice __opcode 16 1)
        let Pm := (BitVec.slice __opcode 5 4)
        let Zdn := (BitVec.slice __opcode 0 5)
        (decode_INCP_Z_P_Z__ size D Pm Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x25#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 13) (Sail.BitVec.extractLsb __opcode 21 9)) == (0b1010011000000#13 : (BitVec 13)))) : Bool) : Bool), 1302, (do
        let size := (BitVec.slice __opcode 22 2)
        let D := (BitVec.slice __opcode 17 1)
        let U := (BitVec.slice __opcode 16 1)
        let Pm := (BitVec.slice __opcode 5 4)
        let Zdn := (BitVec.slice __opcode 0 5)
        (decode_UQINCP_Z_P_Z__ size D U Pm Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x25#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 13) (Sail.BitVec.extractLsb __opcode 21 9)) == (0b1010001000000#13 : (BitVec 13)))) : Bool) : Bool), 1303, (do
        let size := (BitVec.slice __opcode 22 2)
        let D := (BitVec.slice __opcode 17 1)
        let U := (BitVec.slice __opcode 16 1)
        let Pm := (BitVec.slice __opcode 5 4)
        let Zdn := (BitVec.slice __opcode 0 5)
        (decode_SQINCP_Z_P_Z__ size D U Pm Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x25#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 13) (Sail.BitVec.extractLsb __opcode 21 9)) == (0b1010111000000#13 : (BitVec 13)))) : Bool) : Bool), 1304, (do
        let size := (BitVec.slice __opcode 22 2)
        let D := (BitVec.slice __opcode 17 1)
        let U := (BitVec.slice __opcode 16 1)
        let Pm := (BitVec.slice __opcode 5 4)
        let Zdn := (BitVec.slice __opcode 0 5)
        (decode_UQDECP_Z_P_Z__ size D U Pm Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x25#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 13) (Sail.BitVec.extractLsb __opcode 21 9)) == (0b1010101000000#13 : (BitVec 13)))) : Bool) : Bool), 1305, (do
        let size := (BitVec.slice __opcode 22 2)
        let D := (BitVec.slice __opcode 17 1)
        let U := (BitVec.slice __opcode 16 1)
        let Pm := (BitVec.slice __opcode 5 4)
        let Zdn := (BitVec.slice __opcode 0 5)
        (decode_SQDECP_Z_P_Z__ size D U Pm Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0x043#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111001#6 : (BitVec 6)))) : Bool) : Bool), 1306, (do
        let size := (BitVec.slice __opcode 22 2)
        let imm4 := (BitVec.slice __opcode 16 4)
        let D := (BitVec.slice __opcode 10 1)
        let pattern := (BitVec.slice __opcode 5 5)
        let Rdn := (BitVec.slice __opcode 0 5)
        (decode_DECB_R_RS__ size imm4 D pattern Rdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0x047#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111001#6 : (BitVec 6)))) : Bool) : Bool), 1307, (do
        let size := (BitVec.slice __opcode 22 2)
        let imm4 := (BitVec.slice __opcode 16 4)
        let D := (BitVec.slice __opcode 10 1)
        let pattern := (BitVec.slice __opcode 5 5)
        let Rdn := (BitVec.slice __opcode 0 5)
        (decode_DECH_R_RS__ size imm4 D pattern Rdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0x04B#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111001#6 : (BitVec 6)))) : Bool) : Bool), 1308, (do
        let size := (BitVec.slice __opcode 22 2)
        let imm4 := (BitVec.slice __opcode 16 4)
        let D := (BitVec.slice __opcode 10 1)
        let pattern := (BitVec.slice __opcode 5 5)
        let Rdn := (BitVec.slice __opcode 0 5)
        (decode_DECW_R_RS__ size imm4 D pattern Rdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0x04F#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111001#6 : (BitVec 6)))) : Bool) : Bool), 1309, (do
        let size := (BitVec.slice __opcode 22 2)
        let imm4 := (BitVec.slice __opcode 16 4)
        let D := (BitVec.slice __opcode 10 1)
        let pattern := (BitVec.slice __opcode 5 5)
        let Rdn := (BitVec.slice __opcode 0 5)
        (decode_DECD_R_RS__ size imm4 D pattern Rdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0x043#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111000#6 : (BitVec 6)))) : Bool) : Bool), 1310, (do
        let size := (BitVec.slice __opcode 22 2)
        let imm4 := (BitVec.slice __opcode 16 4)
        let D := (BitVec.slice __opcode 10 1)
        let pattern := (BitVec.slice __opcode 5 5)
        let Rdn := (BitVec.slice __opcode 0 5)
        (decode_INCB_R_RS__ size imm4 D pattern
          Rdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0x047#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111000#6 : (BitVec 6)))) : Bool) : Bool), 1311, (do
        let size :=
          (BitVec.slice __opcode 22 2)
        let imm4 :=
          (BitVec.slice __opcode 16 4)
        let D := (BitVec.slice __opcode 10 1)
        let pattern :=
          (BitVec.slice __opcode 5 5)
        let Rdn := (BitVec.slice __opcode 0 5)
        (decode_INCH_R_RS__ size imm4 D
          pattern Rdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0x04B#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111000#6 : (BitVec 6)))) : Bool) : Bool), 1312, (do
        let size :=
          (BitVec.slice __opcode 22 2)
        let imm4 :=
          (BitVec.slice __opcode 16 4)
        let D :=
          (BitVec.slice __opcode 10 1)
        let pattern :=
          (BitVec.slice __opcode 5 5)
        let Rdn :=
          (BitVec.slice __opcode 0 5)
        (decode_INCW_R_RS__ size imm4 D
          pattern Rdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0x04F#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111000#6 : (BitVec 6)))) : Bool) : Bool), 1313, (do
        let size :=
          (BitVec.slice __opcode 22 2)
        let imm4 :=
          (BitVec.slice __opcode 16 4)
        let D :=
          (BitVec.slice __opcode 10 1)
        let pattern :=
          (BitVec.slice __opcode 5 5)
        let Rdn :=
          (BitVec.slice __opcode 0 5)
        (decode_INCD_R_RS__ size imm4
          D pattern Rdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0x042#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111101#6 : (BitVec 6)))) : Bool) : Bool), 1314, (do
        let size :=
          (BitVec.slice __opcode
            22 2)
        let sf :=
          (BitVec.slice __opcode
            20 1)
        let imm4 :=
          (BitVec.slice __opcode
            16 4)
        let D :=
          (BitVec.slice __opcode
            11 1)
        let U :=
          (BitVec.slice __opcode
            10 1)
        let pattern :=
          (BitVec.slice __opcode 5
            5)
        let Rdn :=
          (BitVec.slice __opcode 0
            5)
        (decode_UQINCB_R_RS_UW
          size sf imm4 D U pattern
          Rdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0x046#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111101#6 : (BitVec 6)))) : Bool) : Bool), 1315, (do
        let size :=
          (BitVec.slice
            __opcode 22 2)
        let sf :=
          (BitVec.slice
            __opcode 20 1)
        let imm4 :=
          (BitVec.slice
            __opcode 16 4)
        let D :=
          (BitVec.slice
            __opcode 11 1)
        let U :=
          (BitVec.slice
            __opcode 10 1)
        let pattern :=
          (BitVec.slice
            __opcode 5 5)
        let Rdn :=
          (BitVec.slice
            __opcode 0 5)
        (decode_UQINCH_R_RS_UW
          size sf imm4 D U
          pattern Rdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0x04A#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111101#6 : (BitVec 6)))) : Bool) : Bool), 1316, (do
        let size :=
          (BitVec.slice
            __opcode 22 2)
        let sf :=
          (BitVec.slice
            __opcode 20 1)
        let imm4 :=
          (BitVec.slice
            __opcode 16 4)
        let D :=
          (BitVec.slice
            __opcode 11 1)
        let U :=
          (BitVec.slice
            __opcode 10 1)
        let pattern :=
          (BitVec.slice
            __opcode 5 5)
        let Rdn :=
          (BitVec.slice
            __opcode 0 5)
        (decode_UQINCW_R_RS_UW
          size sf imm4 D U
          pattern Rdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0x04E#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111101#6 : (BitVec 6)))) : Bool) : Bool), 1317, (do
        let size :=
          (BitVec.slice
            __opcode
            22 2)
        let sf :=
          (BitVec.slice
            __opcode
            20 1)
        let imm4 :=
          (BitVec.slice
            __opcode
            16 4)
        let D :=
          (BitVec.slice
            __opcode
            11 1)
        let U :=
          (BitVec.slice
            __opcode
            10 1)
        let pattern :=
          (BitVec.slice
            __opcode 5
            5)
        let Rdn :=
          (BitVec.slice
            __opcode 0
            5)
        (decode_UQINCD_R_RS_UW
          size sf imm4
          D U pattern
          Rdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0x042#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111100#6 : (BitVec 6)))) : Bool) : Bool), 1318, (do
        let size :=
          (BitVec.slice
            __opcode
            22 2)
        let sf :=
          (BitVec.slice
            __opcode
            20 1)
        let imm4 :=
          (BitVec.slice
            __opcode
            16 4)
        let D :=
          (BitVec.slice
            __opcode
            11 1)
        let U :=
          (BitVec.slice
            __opcode
            10 1)
        let pattern :=
          (BitVec.slice
            __opcode
            5 5)
        let Rdn :=
          (BitVec.slice
            __opcode
            0 5)
        (decode_SQINCB_R_RS_SX
          size sf
          imm4 D U
          pattern
          Rdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0x046#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111100#6 : (BitVec 6)))) : Bool) : Bool), 1319, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let sf :=
          (BitVec.slice
            __opcode
            20
            1)
        let imm4 :=
          (BitVec.slice
            __opcode
            16
            4)
        let D :=
          (BitVec.slice
            __opcode
            11
            1)
        let U :=
          (BitVec.slice
            __opcode
            10
            1)
        let pattern :=
          (BitVec.slice
            __opcode
            5
            5)
        let Rdn :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_SQINCH_R_RS_SX
          size
          sf
          imm4
          D U
          pattern
          Rdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0x04A#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111100#6 : (BitVec 6)))) : Bool) : Bool), 1320, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let sf :=
          (BitVec.slice
            __opcode
            20
            1)
        let imm4 :=
          (BitVec.slice
            __opcode
            16
            4)
        let D :=
          (BitVec.slice
            __opcode
            11
            1)
        let U :=
          (BitVec.slice
            __opcode
            10
            1)
        let pattern :=
          (BitVec.slice
            __opcode
            5
            5)
        let Rdn :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_SQINCW_R_RS_SX
          size
          sf
          imm4
          D
          U
          pattern
          Rdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0x04E#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111100#6 : (BitVec 6)))) : Bool) : Bool), 1321, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let sf :=
          (BitVec.slice
            __opcode
            20
            1)
        let imm4 :=
          (BitVec.slice
            __opcode
            16
            4)
        let D :=
          (BitVec.slice
            __opcode
            11
            1)
        let U :=
          (BitVec.slice
            __opcode
            10
            1)
        let pattern :=
          (BitVec.slice
            __opcode
            5
            5)
        let Rdn :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_SQINCD_R_RS_SX
          size
          sf
          imm4
          D
          U
          pattern
          Rdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0x043#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111101#6 : (BitVec 6)))) : Bool) : Bool), 1322, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let sf :=
          (BitVec.slice
            __opcode
            20
            1)
        let imm4 :=
          (BitVec.slice
            __opcode
            16
            4)
        let D :=
          (BitVec.slice
            __opcode
            11
            1)
        let U :=
          (BitVec.slice
            __opcode
            10
            1)
        let pattern :=
          (BitVec.slice
            __opcode
            5
            5)
        let Rdn :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_UQINCB_R_RS_X
          size
          sf
          imm4
          D
          U
          pattern
          Rdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0x047#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111101#6 : (BitVec 6)))) : Bool) : Bool), 1323, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let sf :=
          (BitVec.slice
            __opcode
            20
            1)
        let imm4 :=
          (BitVec.slice
            __opcode
            16
            4)
        let D :=
          (BitVec.slice
            __opcode
            11
            1)
        let U :=
          (BitVec.slice
            __opcode
            10
            1)
        let pattern :=
          (BitVec.slice
            __opcode
            5
            5)
        let Rdn :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_UQINCH_R_RS_X
          size
          sf
          imm4
          D
          U
          pattern
          Rdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0x04B#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111101#6 : (BitVec 6)))) : Bool) : Bool), 1324, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let sf :=
          (BitVec.slice
            __opcode
            20
            1)
        let imm4 :=
          (BitVec.slice
            __opcode
            16
            4)
        let D :=
          (BitVec.slice
            __opcode
            11
            1)
        let U :=
          (BitVec.slice
            __opcode
            10
            1)
        let pattern :=
          (BitVec.slice
            __opcode
            5
            5)
        let Rdn :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_UQINCW_R_RS_X
          size
          sf
          imm4
          D
          U
          pattern
          Rdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0x04F#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111101#6 : (BitVec 6)))) : Bool) : Bool), 1325, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let sf :=
          (BitVec.slice
            __opcode
            20
            1)
        let imm4 :=
          (BitVec.slice
            __opcode
            16
            4)
        let D :=
          (BitVec.slice
            __opcode
            11
            1)
        let U :=
          (BitVec.slice
            __opcode
            10
            1)
        let pattern :=
          (BitVec.slice
            __opcode
            5
            5)
        let Rdn :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_UQINCD_R_RS_X
          size
          sf
          imm4
          D
          U
          pattern
          Rdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0x043#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111100#6 : (BitVec 6)))) : Bool) : Bool), 1326, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let sf :=
          (BitVec.slice
            __opcode
            20
            1)
        let imm4 :=
          (BitVec.slice
            __opcode
            16
            4)
        let D :=
          (BitVec.slice
            __opcode
            11
            1)
        let U :=
          (BitVec.slice
            __opcode
            10
            1)
        let pattern :=
          (BitVec.slice
            __opcode
            5
            5)
        let Rdn :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_SQINCB_R_RS_X
          size
          sf
          imm4
          D
          U
          pattern
          Rdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0x047#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111100#6 : (BitVec 6)))) : Bool) : Bool), 1327, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let sf :=
          (BitVec.slice
            __opcode
            20
            1)
        let imm4 :=
          (BitVec.slice
            __opcode
            16
            4)
        let D :=
          (BitVec.slice
            __opcode
            11
            1)
        let U :=
          (BitVec.slice
            __opcode
            10
            1)
        let pattern :=
          (BitVec.slice
            __opcode
            5
            5)
        let Rdn :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_SQINCH_R_RS_X
          size
          sf
          imm4
          D
          U
          pattern
          Rdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0x04B#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111100#6 : (BitVec 6)))) : Bool) : Bool), 1328, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let sf :=
          (BitVec.slice
            __opcode
            20
            1)
        let imm4 :=
          (BitVec.slice
            __opcode
            16
            4)
        let D :=
          (BitVec.slice
            __opcode
            11
            1)
        let U :=
          (BitVec.slice
            __opcode
            10
            1)
        let pattern :=
          (BitVec.slice
            __opcode
            5
            5)
        let Rdn :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_SQINCW_R_RS_X
          size
          sf
          imm4
          D
          U
          pattern
          Rdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0x04F#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111100#6 : (BitVec 6)))) : Bool) : Bool), 1329, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let sf :=
          (BitVec.slice
            __opcode
            20
            1)
        let imm4 :=
          (BitVec.slice
            __opcode
            16
            4)
        let D :=
          (BitVec.slice
            __opcode
            11
            1)
        let U :=
          (BitVec.slice
            __opcode
            10
            1)
        let pattern :=
          (BitVec.slice
            __opcode
            5
            5)
        let Rdn :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_SQINCD_R_RS_X
          size
          sf
          imm4
          D
          U
          pattern
          Rdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0x042#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111111#6 : (BitVec 6)))) : Bool) : Bool), 1330, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let sf :=
          (BitVec.slice
            __opcode
            20
            1)
        let imm4 :=
          (BitVec.slice
            __opcode
            16
            4)
        let D :=
          (BitVec.slice
            __opcode
            11
            1)
        let U :=
          (BitVec.slice
            __opcode
            10
            1)
        let pattern :=
          (BitVec.slice
            __opcode
            5
            5)
        let Rdn :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_UQDECB_R_RS_UW
          size
          sf
          imm4
          D
          U
          pattern
          Rdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0x046#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111111#6 : (BitVec 6)))) : Bool) : Bool), 1331, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let sf :=
          (BitVec.slice
            __opcode
            20
            1)
        let imm4 :=
          (BitVec.slice
            __opcode
            16
            4)
        let D :=
          (BitVec.slice
            __opcode
            11
            1)
        let U :=
          (BitVec.slice
            __opcode
            10
            1)
        let pattern :=
          (BitVec.slice
            __opcode
            5
            5)
        let Rdn :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_UQDECH_R_RS_UW
          size
          sf
          imm4
          D
          U
          pattern
          Rdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0x04A#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111111#6 : (BitVec 6)))) : Bool) : Bool), 1332, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let sf :=
          (BitVec.slice
            __opcode
            20
            1)
        let imm4 :=
          (BitVec.slice
            __opcode
            16
            4)
        let D :=
          (BitVec.slice
            __opcode
            11
            1)
        let U :=
          (BitVec.slice
            __opcode
            10
            1)
        let pattern :=
          (BitVec.slice
            __opcode
            5
            5)
        let Rdn :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_UQDECW_R_RS_UW
          size
          sf
          imm4
          D
          U
          pattern
          Rdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0x04E#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111111#6 : (BitVec 6)))) : Bool) : Bool), 1333, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let sf :=
          (BitVec.slice
            __opcode
            20
            1)
        let imm4 :=
          (BitVec.slice
            __opcode
            16
            4)
        let D :=
          (BitVec.slice
            __opcode
            11
            1)
        let U :=
          (BitVec.slice
            __opcode
            10
            1)
        let pattern :=
          (BitVec.slice
            __opcode
            5
            5)
        let Rdn :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_UQDECD_R_RS_UW
          size
          sf
          imm4
          D
          U
          pattern
          Rdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0x042#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111110#6 : (BitVec 6)))) : Bool) : Bool), 1334, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let sf :=
          (BitVec.slice
            __opcode
            20
            1)
        let imm4 :=
          (BitVec.slice
            __opcode
            16
            4)
        let D :=
          (BitVec.slice
            __opcode
            11
            1)
        let U :=
          (BitVec.slice
            __opcode
            10
            1)
        let pattern :=
          (BitVec.slice
            __opcode
            5
            5)
        let Rdn :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_SQDECB_R_RS_SX
          size
          sf
          imm4
          D
          U
          pattern
          Rdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0x046#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111110#6 : (BitVec 6)))) : Bool) : Bool), 1335, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let sf :=
          (BitVec.slice
            __opcode
            20
            1)
        let imm4 :=
          (BitVec.slice
            __opcode
            16
            4)
        let D :=
          (BitVec.slice
            __opcode
            11
            1)
        let U :=
          (BitVec.slice
            __opcode
            10
            1)
        let pattern :=
          (BitVec.slice
            __opcode
            5
            5)
        let Rdn :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_SQDECH_R_RS_SX
          size
          sf
          imm4
          D
          U
          pattern
          Rdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0x04A#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111110#6 : (BitVec 6)))) : Bool) : Bool), 1336, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let sf :=
          (BitVec.slice
            __opcode
            20
            1)
        let imm4 :=
          (BitVec.slice
            __opcode
            16
            4)
        let D :=
          (BitVec.slice
            __opcode
            11
            1)
        let U :=
          (BitVec.slice
            __opcode
            10
            1)
        let pattern :=
          (BitVec.slice
            __opcode
            5
            5)
        let Rdn :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_SQDECW_R_RS_SX
          size
          sf
          imm4
          D
          U
          pattern
          Rdn)
        (pure false))⟩ ]

end
end IsaWitness.Std.Cycle.RegistryV2.Model
