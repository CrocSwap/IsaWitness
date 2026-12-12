/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Site
public import ArmFull.Fn.M1085

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.exception

def sVESeg7Sites (__opcode : BitVec 32) : List (Site Bool) := [
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0x04E#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111110#6 : (BitVec 6)))) : Bool) : Bool), 1337, (do
        let size := (BitVec.slice __opcode 22 2)
        let sf := (BitVec.slice __opcode 20 1)
        let imm4 := (BitVec.slice __opcode 16 4)
        let D := (BitVec.slice __opcode 11 1)
        let U := (BitVec.slice __opcode 10 1)
        let pattern := (BitVec.slice __opcode 5 5)
        let Rdn := (BitVec.slice __opcode 0 5)
        (decode_SQDECD_R_RS_SX size sf imm4 D U pattern Rdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0x043#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111111#6 : (BitVec 6)))) : Bool) : Bool), 1338, (do
        let size := (BitVec.slice __opcode 22 2)
        let sf := (BitVec.slice __opcode 20 1)
        let imm4 := (BitVec.slice __opcode 16 4)
        let D := (BitVec.slice __opcode 11 1)
        let U := (BitVec.slice __opcode 10 1)
        let pattern := (BitVec.slice __opcode 5 5)
        let Rdn := (BitVec.slice __opcode 0 5)
        (decode_UQDECB_R_RS_X size sf imm4 D U pattern Rdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0x047#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111111#6 : (BitVec 6)))) : Bool) : Bool), 1339, (do
        let size := (BitVec.slice __opcode 22 2)
        let sf := (BitVec.slice __opcode 20 1)
        let imm4 := (BitVec.slice __opcode 16 4)
        let D := (BitVec.slice __opcode 11 1)
        let U := (BitVec.slice __opcode 10 1)
        let pattern := (BitVec.slice __opcode 5 5)
        let Rdn := (BitVec.slice __opcode 0 5)
        (decode_UQDECH_R_RS_X size sf imm4 D U pattern Rdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0x04B#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111111#6 : (BitVec 6)))) : Bool) : Bool), 1340, (do
        let size := (BitVec.slice __opcode 22 2)
        let sf := (BitVec.slice __opcode 20 1)
        let imm4 := (BitVec.slice __opcode 16 4)
        let D := (BitVec.slice __opcode 11 1)
        let U := (BitVec.slice __opcode 10 1)
        let pattern := (BitVec.slice __opcode 5 5)
        let Rdn := (BitVec.slice __opcode 0 5)
        (decode_UQDECW_R_RS_X size sf imm4 D U pattern Rdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0x04F#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111111#6 : (BitVec 6)))) : Bool) : Bool), 1341, (do
        let size := (BitVec.slice __opcode 22 2)
        let sf := (BitVec.slice __opcode 20 1)
        let imm4 := (BitVec.slice __opcode 16 4)
        let D := (BitVec.slice __opcode 11 1)
        let U := (BitVec.slice __opcode 10 1)
        let pattern := (BitVec.slice __opcode 5 5)
        let Rdn := (BitVec.slice __opcode 0 5)
        (decode_UQDECD_R_RS_X size sf imm4 D U pattern Rdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0x043#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111110#6 : (BitVec 6)))) : Bool) : Bool), 1342, (do
        let size := (BitVec.slice __opcode 22 2)
        let sf := (BitVec.slice __opcode 20 1)
        let imm4 := (BitVec.slice __opcode 16 4)
        let D := (BitVec.slice __opcode 11 1)
        let U := (BitVec.slice __opcode 10 1)
        let pattern := (BitVec.slice __opcode 5 5)
        let Rdn := (BitVec.slice __opcode 0 5)
        (decode_SQDECB_R_RS_X size sf imm4 D U pattern Rdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0x047#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111110#6 : (BitVec 6)))) : Bool) : Bool), 1343, (do
        let size := (BitVec.slice __opcode 22 2)
        let sf := (BitVec.slice __opcode 20 1)
        let imm4 := (BitVec.slice __opcode 16 4)
        let D := (BitVec.slice __opcode 11 1)
        let U := (BitVec.slice __opcode 10 1)
        let pattern := (BitVec.slice __opcode 5 5)
        let Rdn := (BitVec.slice __opcode 0 5)
        (decode_SQDECH_R_RS_X size sf imm4 D U pattern Rdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0x04B#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111110#6 : (BitVec 6)))) : Bool) : Bool), 1344, (do
        let size := (BitVec.slice __opcode 22 2)
        let sf := (BitVec.slice __opcode 20 1)
        let imm4 := (BitVec.slice __opcode 16 4)
        let D := (BitVec.slice __opcode 11 1)
        let U := (BitVec.slice __opcode 10 1)
        let pattern := (BitVec.slice __opcode 5 5)
        let Rdn := (BitVec.slice __opcode 0 5)
        (decode_SQDECW_R_RS_X size sf imm4 D U pattern Rdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0x04F#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111110#6 : (BitVec 6)))) : Bool) : Bool), 1345, (do
        let size := (BitVec.slice __opcode 22 2)
        let sf := (BitVec.slice __opcode 20 1)
        let imm4 := (BitVec.slice __opcode 16 4)
        let D := (BitVec.slice __opcode 11 1)
        let U := (BitVec.slice __opcode 10 1)
        let pattern := (BitVec.slice __opcode 5 5)
        let Rdn := (BitVec.slice __opcode 0 5)
        (decode_SQDECD_R_RS_X size sf imm4 D U pattern Rdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0x042#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111000#6 : (BitVec 6)))) : Bool) : Bool), 1346, (do
        let size := (BitVec.slice __opcode 22 2)
        let imm4 := (BitVec.slice __opcode 16 4)
        let pattern := (BitVec.slice __opcode 5 5)
        let Rd := (BitVec.slice __opcode 0 5)
        (decode_CNTB_R_S__ size imm4 pattern Rd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0x046#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111000#6 : (BitVec 6)))) : Bool) : Bool), 1347, (do
        let size := (BitVec.slice __opcode 22 2)
        let imm4 := (BitVec.slice __opcode 16 4)
        let pattern := (BitVec.slice __opcode 5 5)
        let Rd := (BitVec.slice __opcode 0 5)
        (decode_CNTH_R_S__ size imm4 pattern Rd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0x04A#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111000#6 : (BitVec 6)))) : Bool) : Bool), 1348, (do
        let size := (BitVec.slice __opcode 22 2)
        let imm4 := (BitVec.slice __opcode 16 4)
        let pattern := (BitVec.slice __opcode 5 5)
        let Rd := (BitVec.slice __opcode 0 5)
        (decode_CNTW_R_S__ size imm4 pattern Rd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0x04E#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111000#6 : (BitVec 6)))) : Bool) : Bool), 1349, (do
        let size := (BitVec.slice __opcode 22 2)
        let imm4 := (BitVec.slice __opcode 16 4)
        let pattern := (BitVec.slice __opcode 5 5)
        let Rd := (BitVec.slice __opcode 0 5)
        (decode_CNTD_R_S__ size imm4 pattern Rd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0x047#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b110001#6 : (BitVec 6)))) : Bool) : Bool), 1350, (do
        let size := (BitVec.slice __opcode 22 2)
        let imm4 := (BitVec.slice __opcode 16 4)
        let D := (BitVec.slice __opcode 10 1)
        let pattern := (BitVec.slice __opcode 5 5)
        let Zdn := (BitVec.slice __opcode 0 5)
        (decode_DECH_Z_ZS__ size imm4 D pattern
          Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0x04B#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b110001#6 : (BitVec 6)))) : Bool) : Bool), 1351, (do
        let size :=
          (BitVec.slice __opcode 22 2)
        let imm4 :=
          (BitVec.slice __opcode 16 4)
        let D := (BitVec.slice __opcode 10 1)
        let pattern :=
          (BitVec.slice __opcode 5 5)
        let Zdn := (BitVec.slice __opcode 0 5)
        (decode_DECW_Z_ZS__ size imm4 D
          pattern Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0x04F#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b110001#6 : (BitVec 6)))) : Bool) : Bool), 1352, (do
        let size :=
          (BitVec.slice __opcode 22 2)
        let imm4 :=
          (BitVec.slice __opcode 16 4)
        let D :=
          (BitVec.slice __opcode 10 1)
        let pattern :=
          (BitVec.slice __opcode 5 5)
        let Zdn :=
          (BitVec.slice __opcode 0 5)
        (decode_DECD_Z_ZS__ size imm4 D
          pattern Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0x047#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b110000#6 : (BitVec 6)))) : Bool) : Bool), 1353, (do
        let size :=
          (BitVec.slice __opcode 22 2)
        let imm4 :=
          (BitVec.slice __opcode 16 4)
        let D :=
          (BitVec.slice __opcode 10 1)
        let pattern :=
          (BitVec.slice __opcode 5 5)
        let Zdn :=
          (BitVec.slice __opcode 0 5)
        (decode_INCH_Z_ZS__ size imm4
          D pattern Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0x04B#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b110000#6 : (BitVec 6)))) : Bool) : Bool), 1354, (do
        let size :=
          (BitVec.slice __opcode
            22 2)
        let imm4 :=
          (BitVec.slice __opcode
            16 4)
        let D :=
          (BitVec.slice __opcode
            10 1)
        let pattern :=
          (BitVec.slice __opcode 5
            5)
        let Zdn :=
          (BitVec.slice __opcode 0
            5)
        (decode_INCW_Z_ZS__ size
          imm4 D pattern Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0x04F#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b110000#6 : (BitVec 6)))) : Bool) : Bool), 1355, (do
        let size :=
          (BitVec.slice
            __opcode 22 2)
        let imm4 :=
          (BitVec.slice
            __opcode 16 4)
        let D :=
          (BitVec.slice
            __opcode 10 1)
        let pattern :=
          (BitVec.slice
            __opcode 5 5)
        let Zdn :=
          (BitVec.slice
            __opcode 0 5)
        (decode_INCD_Z_ZS__
          size imm4 D pattern
          Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0x046#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b110001#6 : (BitVec 6)))) : Bool) : Bool), 1356, (do
        let size :=
          (BitVec.slice
            __opcode 22 2)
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
        let Zdn :=
          (BitVec.slice
            __opcode 0 5)
        (decode_UQINCH_Z_ZS__
          size imm4 D U
          pattern Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0x04A#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b110001#6 : (BitVec 6)))) : Bool) : Bool), 1357, (do
        let size :=
          (BitVec.slice
            __opcode
            22 2)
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
        let Zdn :=
          (BitVec.slice
            __opcode 0
            5)
        (decode_UQINCW_Z_ZS__
          size imm4 D
          U pattern
          Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0x04E#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b110001#6 : (BitVec 6)))) : Bool) : Bool), 1358, (do
        let size :=
          (BitVec.slice
            __opcode
            22 2)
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
        let Zdn :=
          (BitVec.slice
            __opcode
            0 5)
        (decode_UQINCD_Z_ZS__
          size
          imm4 D U
          pattern
          Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0x046#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b110000#6 : (BitVec 6)))) : Bool) : Bool), 1359, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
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
        let Zdn :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_SQINCH_Z_ZS__
          size
          imm4
          D U
          pattern
          Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0x04A#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b110000#6 : (BitVec 6)))) : Bool) : Bool), 1360, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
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
        let Zdn :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_SQINCW_Z_ZS__
          size
          imm4
          D
          U
          pattern
          Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0x04E#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b110000#6 : (BitVec 6)))) : Bool) : Bool), 1361, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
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
        let Zdn :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_SQINCD_Z_ZS__
          size
          imm4
          D
          U
          pattern
          Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0x046#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b110011#6 : (BitVec 6)))) : Bool) : Bool), 1362, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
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
        let Zdn :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_UQDECH_Z_ZS__
          size
          imm4
          D
          U
          pattern
          Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0x04A#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b110011#6 : (BitVec 6)))) : Bool) : Bool), 1363, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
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
        let Zdn :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_UQDECW_Z_ZS__
          size
          imm4
          D
          U
          pattern
          Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0x04E#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b110011#6 : (BitVec 6)))) : Bool) : Bool), 1364, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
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
        let Zdn :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_UQDECD_Z_ZS__
          size
          imm4
          D
          U
          pattern
          Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0x046#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b110010#6 : (BitVec 6)))) : Bool) : Bool), 1365, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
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
        let Zdn :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_SQDECH_Z_ZS__
          size
          imm4
          D
          U
          pattern
          Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0x04A#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b110010#6 : (BitVec 6)))) : Bool) : Bool), 1366, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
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
        let Zdn :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_SQDECW_Z_ZS__
          size
          imm4
          D
          U
          pattern
          Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0x04E#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b110010#6 : (BitVec 6)))) : Bool) : Bool), 1367, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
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
        let Zdn :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_SQDECD_Z_ZS__
          size
          imm4
          D
          U
          pattern
          Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b001001011#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001000#6 : (BitVec 6))) && ((Sail.BitVec.castWidth (m := 5) (Sail.BitVec.extractLsb __opcode 4 0)) == (0b00000#5 : (BitVec 5)))))) : Bool) : Bool), 1368, (do
        let sz :=
          (BitVec.slice
            __opcode
            22
            1)
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let ne :=
          (BitVec.slice
            __opcode
            4
            1)
        (decode_CTERMEQ_RR__
          sz
          Rm
          Rn
          ne)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b001001011#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001000#6 : (BitVec 6))) && ((Sail.BitVec.castWidth (m := 5) (Sail.BitVec.extractLsb __opcode 4 0)) == (0b10000#5 : (BitVec 5)))))) : Bool) : Bool), 1369, (do
        let sz :=
          (BitVec.slice
            __opcode
            22
            1)
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let ne :=
          (BitVec.slice
            __opcode
            4
            1)
        (decode_CTERMNE_RR__
          sz
          Rm
          Rn
          ne)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x25#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b111001110#9 : (BitVec 9)))) : Bool) : Bool), 1370, (do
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
        let Zd :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_FDUP_Z_I__
          size
          imm8
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x05#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 21 20)) == (0b01#2 : (BitVec 2))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b110#3 : (BitVec 3))))) : Bool) : Bool), 1371, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let Pg :=
          (BitVec.slice
            __opcode
            16
            4)
        let imm8 :=
          (BitVec.slice
            __opcode
            5
            8)
        let Zd :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_FCPY_Z_P_I__
          size
          Pg
          imm8
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x25#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 21 14)) == (0xE3#8 : (BitVec 8)))) : Bool) : Bool), 1372, (do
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
        let Zd :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_DUP_Z_I__
          size
          sh
          imm8
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x05#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 21 20)) == (0b01#2 : (BitVec 2))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 15 14)) == (0b01#2 : (BitVec 2))))) : Bool) : Bool), 1373, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let Pg :=
          (BitVec.slice
            __opcode
            16
            4)
        let M :=
          (BitVec.slice
            __opcode
            14
            1)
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
        let Zd :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_CPY_Z_P_I__
          size
          Pg
          M
          sh
          imm8
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x05#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 21 20)) == (0b01#2 : (BitVec 2))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 15 14)) == (0b00#2 : (BitVec 2))))) : Bool) : Bool), 1374, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let Pg :=
          (BitVec.slice
            __opcode
            16
            4)
        let M :=
          (BitVec.slice
            __opcode
            14
            1)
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
        let Zd :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_CPY_Z_O_I__
          size
          Pg
          M
          sh
          imm8
          Zd)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 14) (Sail.BitVec.extractLsb __opcode 31 18)) == (0b00000101110000#14 : (BitVec 14))) : Bool) : Bool), 1375, (do
        let imm13 :=
          (BitVec.slice
            __opcode
            5
            13)
        let Zd :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_DUPM_Z_I__
          imm13
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b010001101#9 : (BitVec 9)))) : Bool) : Bool), 1376, (do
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
        (decode_UXTB_Z_P_Z__
          size
          U
          Pg
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b010011101#9 : (BitVec 9)))) : Bool) : Bool), 1377, (do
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
        (decode_UXTH_Z_P_Z__
          size
          U
          Pg
          Zn
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x04#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 21 13)) == (0b010101101#9 : (BitVec 9)))) : Bool) : Bool), 1378, (do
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
        (decode_UXTW_Z_P_Z__
          size
          U
          Pg
          Zn
          Zd)
        (pure false))⟩ ]

end
end IsaWitness.Std.Cycle.RegistryV2.Model
