/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Site
public import ArmFull.Fn.M1502

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.exception

def sVESeg28Sites (__opcode : BitVec 32) : List (Site Unit) := [
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10000100100#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b100#3 : (BitVec 3)))) : Bool) : Bool), 2177, (do
        let msz := (BitVec.slice __opcode 23 2)
        let Rm := (BitVec.slice __opcode 16 5)
        let U := (BitVec.slice __opcode 13 1)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 0 5)
        (decode_LDNT1SH_Z_P_AR_S_x32_unscaled msz Rm U Pg Zn Zt))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11000100000#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b110#3 : (BitVec 3)))) : Bool) : Bool), 2178, (do
        let msz := (BitVec.slice __opcode 23 2)
        let Rm := (BitVec.slice __opcode 16 5)
        let U := (BitVec.slice __opcode 14 1)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 0 5)
        (decode_LDNT1B_Z_P_AR_D_64_unscaled msz Rm U Pg Zn Zt))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11000100100#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b110#3 : (BitVec 3)))) : Bool) : Bool), 2179, (do
        let msz := (BitVec.slice __opcode 23 2)
        let Rm := (BitVec.slice __opcode 16 5)
        let U := (BitVec.slice __opcode 14 1)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 0 5)
        (decode_LDNT1H_Z_P_AR_D_64_unscaled msz Rm U Pg Zn Zt))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11000101000#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b110#3 : (BitVec 3)))) : Bool) : Bool), 2180, (do
        let msz := (BitVec.slice __opcode 23 2)
        let Rm := (BitVec.slice __opcode 16 5)
        let U := (BitVec.slice __opcode 14 1)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 0 5)
        (decode_LDNT1W_Z_P_AR_D_64_unscaled msz Rm U Pg Zn Zt))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11000101100#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b110#3 : (BitVec 3)))) : Bool) : Bool), 2181, (do
        let msz := (BitVec.slice __opcode 23 2)
        let Rm := (BitVec.slice __opcode 16 5)
        let U := (BitVec.slice __opcode 14 1)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 0 5)
        (decode_LDNT1D_Z_P_AR_D_64_unscaled msz Rm U Pg Zn Zt))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11000100000#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b100#3 : (BitVec 3)))) : Bool) : Bool), 2182, (do
        let msz := (BitVec.slice __opcode 23 2)
        let Rm := (BitVec.slice __opcode 16 5)
        let U := (BitVec.slice __opcode 14 1)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 0 5)
        (decode_LDNT1SB_Z_P_AR_D_64_unscaled msz Rm U Pg Zn Zt))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11000100100#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b100#3 : (BitVec 3)))) : Bool) : Bool), 2183, (do
        let msz := (BitVec.slice __opcode 23 2)
        let Rm := (BitVec.slice __opcode 16 5)
        let U := (BitVec.slice __opcode 14 1)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 0 5)
        (decode_LDNT1SH_Z_P_AR_D_64_unscaled msz Rm U Pg Zn Zt))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11000101000#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b100#3 : (BitVec 3)))) : Bool) : Bool), 2184, (do
        let msz := (BitVec.slice __opcode 23 2)
        let Rm := (BitVec.slice __opcode 16 5)
        let U := (BitVec.slice __opcode 14 1)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 0 5)
        (decode_LDNT1SW_Z_P_AR_D_64_unscaled msz Rm U Pg Zn Zt))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11100100010#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b001#3 : (BitVec 3)))) : Bool) : Bool), 2185, (do
        let msz := (BitVec.slice __opcode 23 2)
        let Rm := (BitVec.slice __opcode 16 5)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 0 5)
        (decode_STNT1B_Z_P_AR_S_x32_unscaled msz Rm Pg Zn Zt))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11100100110#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b001#3 : (BitVec 3)))) : Bool) : Bool), 2186, (do
        let msz := (BitVec.slice __opcode 23 2)
        let Rm := (BitVec.slice __opcode 16 5)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 0 5)
        (decode_STNT1H_Z_P_AR_S_x32_unscaled msz Rm Pg Zn Zt))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11100101010#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b001#3 : (BitVec 3)))) : Bool) : Bool), 2187, (do
        let msz := (BitVec.slice __opcode 23 2)
        let Rm := (BitVec.slice __opcode 16 5)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 0 5)
        (decode_STNT1W_Z_P_AR_S_x32_unscaled msz Rm Pg Zn Zt))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11100100000#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b001#3 : (BitVec 3)))) : Bool) : Bool), 2188, (do
        let msz := (BitVec.slice __opcode 23 2)
        let Rm := (BitVec.slice __opcode 16 5)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 0 5)
        (decode_STNT1B_Z_P_AR_D_64_unscaled msz Rm Pg Zn
          Zt))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11100100100#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b001#3 : (BitVec 3)))) : Bool) : Bool), 2189, (do
        let msz := (BitVec.slice __opcode 23 2)
        let Rm := (BitVec.slice __opcode 16 5)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 0 5)
        (decode_STNT1H_Z_P_AR_D_64_unscaled msz Rm Pg
          Zn Zt))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11100101000#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b001#3 : (BitVec 3)))) : Bool) : Bool), 2190, (do
        let msz := (BitVec.slice __opcode 23 2)
        let Rm := (BitVec.slice __opcode 16 5)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 0 5)
        (decode_STNT1W_Z_P_AR_D_64_unscaled msz Rm
          Pg Zn Zt))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11100101100#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b001#3 : (BitVec 3)))) : Bool) : Bool), 2191, (do
        let msz :=
          (BitVec.slice __opcode 23 2)
        let Rm := (BitVec.slice __opcode 16 5)
        let Pg := (BitVec.slice __opcode 10 3)
        let Zn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 0 5)
        (decode_STNT1D_Z_P_AR_D_64_unscaled
          msz Rm Pg Zn Zt))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11000100000#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b101#3 : (BitVec 3)))) : Bool) : Bool), 2192, (do
        let Rm :=
          (BitVec.slice __opcode 16 5)
        let Pg :=
          (BitVec.slice __opcode 10 3)
        let Zn :=
          (BitVec.slice __opcode 5 5)
        let Zt :=
          (BitVec.slice __opcode 0 5)
        (decode_LD1Q_Z_P_AR_D_64_unscaled
          Rm Pg Zn Zt))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11100100001#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b001#3 : (BitVec 3)))) : Bool) : Bool), 2193, (do
        let Rm :=
          (BitVec.slice __opcode 16 5)
        let Pg :=
          (BitVec.slice __opcode 10 3)
        let Zn :=
          (BitVec.slice __opcode 5 5)
        let Zt :=
          (BitVec.slice __opcode 0 5)
        (decode_ST1Q_Z_P_AR_D_64_unscaled
          Rm Pg Zn Zt))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 21) (Sail.BitVec.extractLsb __opcode 31 11)) == (0b000001001011111101011#21 : (BitVec 21))) : Bool) : Bool), 2727, (do
        let imm6 :=
          (BitVec.slice __opcode 5
            6)
        let Rd :=
          (BitVec.slice __opcode 0
            5)
        (decode_RDSVL_R_I__ imm6
          Rd))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b00000100011#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 5) (Sail.BitVec.extractLsb __opcode 15 11)) == (0b01011#5 : (BitVec 5)))) : Bool) : Bool), 2728, (do
        let Rn :=
          (BitVec.slice
            __opcode 16 5)
        let imm6 :=
          (BitVec.slice
            __opcode 5 6)
        let Rd :=
          (BitVec.slice
            __opcode 0 5)
        (decode_ADDSPL_R_RI__
          Rn imm6 Rd))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b00000100001#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 5) (Sail.BitVec.extractLsb __opcode 15 11)) == (0b01011#5 : (BitVec 5)))) : Bool) : Bool), 2729, (do
        let Rn :=
          (BitVec.slice
            __opcode 16 5)
        let imm6 :=
          (BitVec.slice
            __opcode 5 6)
        let Rd :=
          (BitVec.slice
            __opcode 0 5)
        (decode_ADDSVL_R_RI__
          Rn imm6 Rd))⟩ ]

end
end IsaWitness.Std.Cycle.RegistryV2.Model
