/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Site
public import ArmFull.Fn.M1497

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.exception

def sVESeg23Sites (__opcode : BitVec 32) : List (Site Bool) := [
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA5C#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b101#3 : (BitVec 3)))) : Bool) : Bool), 1974, (do
        let dtype := (BitVec.slice __opcode 21 4)
        let imm4 := (BitVec.slice __opcode 16 4)
        let Pg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 0 5)
        (decode_LD1SB_Z_P_BI_S16 dtype imm4 Pg Rn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA5E#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b101#3 : (BitVec 3)))) : Bool) : Bool), 1975, (do
        let dtype := (BitVec.slice __opcode 21 4)
        let imm4 := (BitVec.slice __opcode 16 4)
        let Pg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 0 5)
        (decode_LD1D_Z_P_BI_U64 dtype imm4 Pg Rn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA41#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b101#3 : (BitVec 3)))) : Bool) : Bool), 1976, (do
        let dtype := (BitVec.slice __opcode 21 4)
        let imm4 := (BitVec.slice __opcode 16 4)
        let Pg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 0 5)
        (decode_LDNF1B_Z_P_BI_U8 dtype imm4 Pg Rn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA43#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b101#3 : (BitVec 3)))) : Bool) : Bool), 1977, (do
        let dtype := (BitVec.slice __opcode 21 4)
        let imm4 := (BitVec.slice __opcode 16 4)
        let Pg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 0 5)
        (decode_LDNF1B_Z_P_BI_U16 dtype imm4 Pg Rn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA45#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b101#3 : (BitVec 3)))) : Bool) : Bool), 1978, (do
        let dtype := (BitVec.slice __opcode 21 4)
        let imm4 := (BitVec.slice __opcode 16 4)
        let Pg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 0 5)
        (decode_LDNF1B_Z_P_BI_U32 dtype imm4 Pg Rn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA47#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b101#3 : (BitVec 3)))) : Bool) : Bool), 1979, (do
        let dtype := (BitVec.slice __opcode 21 4)
        let imm4 := (BitVec.slice __opcode 16 4)
        let Pg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 0 5)
        (decode_LDNF1B_Z_P_BI_U64 dtype imm4 Pg Rn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA49#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b101#3 : (BitVec 3)))) : Bool) : Bool), 1980, (do
        let dtype := (BitVec.slice __opcode 21 4)
        let imm4 := (BitVec.slice __opcode 16 4)
        let Pg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 0 5)
        (decode_LDNF1SW_Z_P_BI_S64 dtype imm4 Pg Rn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA4B#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b101#3 : (BitVec 3)))) : Bool) : Bool), 1981, (do
        let dtype := (BitVec.slice __opcode 21 4)
        let imm4 := (BitVec.slice __opcode 16 4)
        let Pg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 0 5)
        (decode_LDNF1H_Z_P_BI_U16 dtype imm4 Pg Rn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA4D#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b101#3 : (BitVec 3)))) : Bool) : Bool), 1982, (do
        let dtype := (BitVec.slice __opcode 21 4)
        let imm4 := (BitVec.slice __opcode 16 4)
        let Pg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 0 5)
        (decode_LDNF1H_Z_P_BI_U32 dtype imm4 Pg Rn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA4F#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b101#3 : (BitVec 3)))) : Bool) : Bool), 1983, (do
        let dtype := (BitVec.slice __opcode 21 4)
        let imm4 := (BitVec.slice __opcode 16 4)
        let Pg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 0 5)
        (decode_LDNF1H_Z_P_BI_U64 dtype imm4 Pg Rn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA51#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b101#3 : (BitVec 3)))) : Bool) : Bool), 1984, (do
        let dtype := (BitVec.slice __opcode 21 4)
        let imm4 := (BitVec.slice __opcode 16 4)
        let Pg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 0 5)
        (decode_LDNF1SH_Z_P_BI_S64 dtype imm4 Pg Rn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA53#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b101#3 : (BitVec 3)))) : Bool) : Bool), 1985, (do
        let dtype := (BitVec.slice __opcode 21 4)
        let imm4 := (BitVec.slice __opcode 16 4)
        let Pg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 0 5)
        (decode_LDNF1SH_Z_P_BI_S32 dtype imm4 Pg Rn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA55#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b101#3 : (BitVec 3)))) : Bool) : Bool), 1986, (do
        let dtype := (BitVec.slice __opcode 21 4)
        let imm4 := (BitVec.slice __opcode 16 4)
        let Pg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 0 5)
        (decode_LDNF1W_Z_P_BI_U32 dtype imm4 Pg Rn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA57#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b101#3 : (BitVec 3)))) : Bool) : Bool), 1987, (do
        let dtype := (BitVec.slice __opcode 21 4)
        let imm4 := (BitVec.slice __opcode 16 4)
        let Pg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 0 5)
        (decode_LDNF1W_Z_P_BI_U64 dtype imm4 Pg Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA59#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b101#3 : (BitVec 3)))) : Bool) : Bool), 1988, (do
        let dtype :=
          (BitVec.slice __opcode 21 4)
        let imm4 :=
          (BitVec.slice __opcode 16 4)
        let Pg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 0 5)
        (decode_LDNF1SB_Z_P_BI_S64 dtype imm4
          Pg Rn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA5B#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b101#3 : (BitVec 3)))) : Bool) : Bool), 1989, (do
        let dtype :=
          (BitVec.slice __opcode 21 4)
        let imm4 :=
          (BitVec.slice __opcode 16 4)
        let Pg :=
          (BitVec.slice __opcode 10 3)
        let Rn :=
          (BitVec.slice __opcode 5 5)
        let Zt :=
          (BitVec.slice __opcode 0 5)
        (decode_LDNF1SB_Z_P_BI_S32 dtype
          imm4 Pg Rn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA5D#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b101#3 : (BitVec 3)))) : Bool) : Bool), 1990, (do
        let dtype :=
          (BitVec.slice __opcode 21 4)
        let imm4 :=
          (BitVec.slice __opcode 16 4)
        let Pg :=
          (BitVec.slice __opcode 10 3)
        let Rn :=
          (BitVec.slice __opcode 5 5)
        let Zt :=
          (BitVec.slice __opcode 0 5)
        (decode_LDNF1SB_Z_P_BI_S16
          dtype imm4 Pg Rn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA5F#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b101#3 : (BitVec 3)))) : Bool) : Bool), 1991, (do
        let dtype :=
          (BitVec.slice __opcode
            21 4)
        let imm4 :=
          (BitVec.slice __opcode
            16 4)
        let Pg :=
          (BitVec.slice __opcode
            10 3)
        let Rn :=
          (BitVec.slice __opcode 5
            5)
        let Zt :=
          (BitVec.slice __opcode 0
            5)
        (decode_LDNF1D_Z_P_BI_U64
          dtype imm4 Pg Rn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA51#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b001#3 : (BitVec 3)))) : Bool) : Bool), 1992, (do
        let dtype :=
          (BitVec.slice
            __opcode 23 2)
        let imm4 :=
          (BitVec.slice
            __opcode 16 4)
        let Pg :=
          (BitVec.slice
            __opcode 10 3)
        let Rn :=
          (BitVec.slice
            __opcode 5 5)
        let Zt :=
          (BitVec.slice
            __opcode 0 5)
        (decode_LD1W_Z_P_BI_U128
          dtype imm4 Pg Rn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA59#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b001#3 : (BitVec 3)))) : Bool) : Bool), 1993, (do
        let dtype :=
          (BitVec.slice
            __opcode 23 2)
        let imm4 :=
          (BitVec.slice
            __opcode 16 4)
        let Pg :=
          (BitVec.slice
            __opcode 10 3)
        let Rn :=
          (BitVec.slice
            __opcode 5 5)
        let Zt :=
          (BitVec.slice
            __opcode 0 5)
        (decode_LD1D_Z_P_BI_U128
          dtype imm4 Pg Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA40#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b111#3 : (BitVec 3)))) : Bool) : Bool), 1994, (do
        let msz :=
          (BitVec.slice
            __opcode
            23 2)
        let imm4 :=
          (BitVec.slice
            __opcode
            16 4)
        let Pg :=
          (BitVec.slice
            __opcode
            10 3)
        let Rn :=
          (BitVec.slice
            __opcode 5
            5)
        let Zt :=
          (BitVec.slice
            __opcode 0
            5)
        (decode_LDNT1B_Z_P_BI_Contiguous
          msz imm4 Pg
          Rn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA48#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b111#3 : (BitVec 3)))) : Bool) : Bool), 1995, (do
        let msz :=
          (BitVec.slice
            __opcode
            23 2)
        let imm4 :=
          (BitVec.slice
            __opcode
            16 4)
        let Pg :=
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
            0 5)
        (decode_LDNT1H_Z_P_BI_Contiguous
          msz imm4
          Pg Rn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA50#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b111#3 : (BitVec 3)))) : Bool) : Bool), 1996, (do
        let msz :=
          (BitVec.slice
            __opcode
            23
            2)
        let imm4 :=
          (BitVec.slice
            __opcode
            16
            4)
        let Pg :=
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
            0
            5)
        (decode_LDNT1W_Z_P_BI_Contiguous
          msz
          imm4
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA58#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b111#3 : (BitVec 3)))) : Bool) : Bool), 1997, (do
        let msz :=
          (BitVec.slice
            __opcode
            23
            2)
        let imm4 :=
          (BitVec.slice
            __opcode
            16
            4)
        let Pg :=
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
            0
            5)
        (decode_LDNT1D_Z_P_BI_Contiguous
          msz
          imm4
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA42#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b111#3 : (BitVec 3)))) : Bool) : Bool), 1998, (do
        let msz :=
          (BitVec.slice
            __opcode
            23
            2)
        let imm4 :=
          (BitVec.slice
            __opcode
            16
            4)
        let Pg :=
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
            0
            5)
        (decode_LD2B_Z_P_BI_Contiguous
          msz
          imm4
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA4A#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b111#3 : (BitVec 3)))) : Bool) : Bool), 1999, (do
        let msz :=
          (BitVec.slice
            __opcode
            23
            2)
        let imm4 :=
          (BitVec.slice
            __opcode
            16
            4)
        let Pg :=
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
            0
            5)
        (decode_LD2H_Z_P_BI_Contiguous
          msz
          imm4
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA52#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b111#3 : (BitVec 3)))) : Bool) : Bool), 2000, (do
        let msz :=
          (BitVec.slice
            __opcode
            23
            2)
        let imm4 :=
          (BitVec.slice
            __opcode
            16
            4)
        let Pg :=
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
            0
            5)
        (decode_LD2W_Z_P_BI_Contiguous
          msz
          imm4
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA5A#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b111#3 : (BitVec 3)))) : Bool) : Bool), 2001, (do
        let msz :=
          (BitVec.slice
            __opcode
            23
            2)
        let imm4 :=
          (BitVec.slice
            __opcode
            16
            4)
        let Pg :=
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
            0
            5)
        (decode_LD2D_Z_P_BI_Contiguous
          msz
          imm4
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA44#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b111#3 : (BitVec 3)))) : Bool) : Bool), 2002, (do
        let msz :=
          (BitVec.slice
            __opcode
            23
            2)
        let imm4 :=
          (BitVec.slice
            __opcode
            16
            4)
        let Pg :=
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
            0
            5)
        (decode_LD3B_Z_P_BI_Contiguous
          msz
          imm4
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA4C#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b111#3 : (BitVec 3)))) : Bool) : Bool), 2003, (do
        let msz :=
          (BitVec.slice
            __opcode
            23
            2)
        let imm4 :=
          (BitVec.slice
            __opcode
            16
            4)
        let Pg :=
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
            0
            5)
        (decode_LD3H_Z_P_BI_Contiguous
          msz
          imm4
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA54#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b111#3 : (BitVec 3)))) : Bool) : Bool), 2004, (do
        let msz :=
          (BitVec.slice
            __opcode
            23
            2)
        let imm4 :=
          (BitVec.slice
            __opcode
            16
            4)
        let Pg :=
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
            0
            5)
        (decode_LD3W_Z_P_BI_Contiguous
          msz
          imm4
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA5C#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b111#3 : (BitVec 3)))) : Bool) : Bool), 2005, (do
        let msz :=
          (BitVec.slice
            __opcode
            23
            2)
        let imm4 :=
          (BitVec.slice
            __opcode
            16
            4)
        let Pg :=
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
            0
            5)
        (decode_LD3D_Z_P_BI_Contiguous
          msz
          imm4
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA46#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b111#3 : (BitVec 3)))) : Bool) : Bool), 2006, (do
        let msz :=
          (BitVec.slice
            __opcode
            23
            2)
        let imm4 :=
          (BitVec.slice
            __opcode
            16
            4)
        let Pg :=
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
            0
            5)
        (decode_LD4B_Z_P_BI_Contiguous
          msz
          imm4
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA4E#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b111#3 : (BitVec 3)))) : Bool) : Bool), 2007, (do
        let msz :=
          (BitVec.slice
            __opcode
            23
            2)
        let imm4 :=
          (BitVec.slice
            __opcode
            16
            4)
        let Pg :=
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
            0
            5)
        (decode_LD4H_Z_P_BI_Contiguous
          msz
          imm4
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA56#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b111#3 : (BitVec 3)))) : Bool) : Bool), 2008, (do
        let msz :=
          (BitVec.slice
            __opcode
            23
            2)
        let imm4 :=
          (BitVec.slice
            __opcode
            16
            4)
        let Pg :=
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
            0
            5)
        (decode_LD4W_Z_P_BI_Contiguous
          msz
          imm4
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA5E#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b111#3 : (BitVec 3)))) : Bool) : Bool), 2009, (do
        let msz :=
          (BitVec.slice
            __opcode
            23
            2)
        let imm4 :=
          (BitVec.slice
            __opcode
            16
            4)
        let Pg :=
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
            0
            5)
        (decode_LD4D_Z_P_BI_Contiguous
          msz
          imm4
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA49#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b111#3 : (BitVec 3)))) : Bool) : Bool), 2010, (do
        let num :=
          (BitVec.slice
            __opcode
            23
            2)
        let imm4 :=
          (BitVec.slice
            __opcode
            16
            4)
        let Pg :=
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
            0
            5)
        (decode_LD2Q_Z_P_BI_Contiguous
          num
          imm4
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA51#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b111#3 : (BitVec 3)))) : Bool) : Bool), 2011, (do
        let num :=
          (BitVec.slice
            __opcode
            23
            2)
        let imm4 :=
          (BitVec.slice
            __opcode
            16
            4)
        let Pg :=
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
            0
            5)
        (decode_LD3Q_Z_P_BI_Contiguous
          num
          imm4
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA59#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b111#3 : (BitVec 3)))) : Bool) : Bool), 2012, (do
        let num :=
          (BitVec.slice
            __opcode
            23
            2)
        let imm4 :=
          (BitVec.slice
            __opcode
            16
            4)
        let Pg :=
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
            0
            5)
        (decode_LD4Q_Z_P_BI_Contiguous
          num
          imm4
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA40#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b001#3 : (BitVec 3)))) : Bool) : Bool), 2013, (do
        let msz :=
          (BitVec.slice
            __opcode
            23
            2)
        let ssz :=
          (BitVec.slice
            __opcode
            21
            2)
        let imm4 :=
          (BitVec.slice
            __opcode
            16
            4)
        let Pg :=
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
            0
            5)
        (decode_LD1RQB_Z_P_BI_U8
          msz
          ssz
          imm4
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA48#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b001#3 : (BitVec 3)))) : Bool) : Bool), 2014, (do
        let msz :=
          (BitVec.slice
            __opcode
            23
            2)
        let ssz :=
          (BitVec.slice
            __opcode
            21
            2)
        let imm4 :=
          (BitVec.slice
            __opcode
            16
            4)
        let Pg :=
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
            0
            5)
        (decode_LD1RQH_Z_P_BI_U16
          msz
          ssz
          imm4
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA50#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b001#3 : (BitVec 3)))) : Bool) : Bool), 2015, (do
        let msz :=
          (BitVec.slice
            __opcode
            23
            2)
        let ssz :=
          (BitVec.slice
            __opcode
            21
            2)
        let imm4 :=
          (BitVec.slice
            __opcode
            16
            4)
        let Pg :=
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
            0
            5)
        (decode_LD1RQW_Z_P_BI_U32
          msz
          ssz
          imm4
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA58#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b001#3 : (BitVec 3)))) : Bool) : Bool), 2016, (do
        let msz :=
          (BitVec.slice
            __opcode
            23
            2)
        let ssz :=
          (BitVec.slice
            __opcode
            21
            2)
        let imm4 :=
          (BitVec.slice
            __opcode
            16
            4)
        let Pg :=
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
            0
            5)
        (decode_LD1RQD_Z_P_BI_U64
          msz
          ssz
          imm4
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA42#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b001#3 : (BitVec 3)))) : Bool) : Bool), 2017, (do
        let msz :=
          (BitVec.slice
            __opcode
            23
            2)
        let ssz :=
          (BitVec.slice
            __opcode
            21
            2)
        let imm4 :=
          (BitVec.slice
            __opcode
            16
            4)
        let Pg :=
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
            0
            5)
        (decode_LD1ROB_Z_P_BI_U8
          msz
          ssz
          imm4
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xA4A#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b001#3 : (BitVec 3)))) : Bool) : Bool), 2018, (do
        let msz :=
          (BitVec.slice
            __opcode
            23
            2)
        let ssz :=
          (BitVec.slice
            __opcode
            21
            2)
        let imm4 :=
          (BitVec.slice
            __opcode
            16
            4)
        let Pg :=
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
            0
            5)
        (decode_LD1ROH_Z_P_BI_U16
          msz
          ssz
          imm4
          Pg
          Rn
          Zt)
        (pure false))⟩ ]

end
end IsaWitness.Std.Cycle.RegistryV2.Model
