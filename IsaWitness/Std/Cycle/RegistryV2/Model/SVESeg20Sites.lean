/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Site
public import ArmFull.Fn.M1494

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.exception

def sVESeg20Sites (__opcode : BitVec 32) : List (Site Bool) := [
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b100001010#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b011#3 : (BitVec 3))))) : Bool) : Bool), 1848, (do
        let xs := (BitVec.slice __opcode 22 1)
        let Zm := (BitVec.slice __opcode 16 5)
        let U := (BitVec.slice __opcode 14 1)
        let ff := (BitVec.slice __opcode 13 1)
        let Pg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 0 5)
        (decode_LDFF1W_Z_P_BZ_S_x32_unscaled xs Zm U ff Pg Rn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b100001000#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b000#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1)))))) : Bool) : Bool), 1849, (do
        let xs := (BitVec.slice __opcode 22 1)
        let Zm := (BitVec.slice __opcode 16 5)
        let msz := (BitVec.slice __opcode 13 2)
        let Pg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let prfop := (BitVec.slice __opcode 0 4)
        (decode_PRFB_I_P_BZ_S_x32_scaled xs Zm msz Pg Rn prfop)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b100001000#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b001#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1)))))) : Bool) : Bool), 1850, (do
        let xs := (BitVec.slice __opcode 22 1)
        let Zm := (BitVec.slice __opcode 16 5)
        let msz := (BitVec.slice __opcode 13 2)
        let Pg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let prfop := (BitVec.slice __opcode 0 4)
        (decode_PRFH_I_P_BZ_S_x32_scaled xs Zm msz Pg Rn prfop)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b100001000#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b010#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1)))))) : Bool) : Bool), 1851, (do
        let xs := (BitVec.slice __opcode 22 1)
        let Zm := (BitVec.slice __opcode 16 5)
        let msz := (BitVec.slice __opcode 13 2)
        let Pg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let prfop := (BitVec.slice __opcode 0 4)
        (decode_PRFW_I_P_BZ_S_x32_scaled xs Zm msz Pg Rn prfop)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b100001000#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b011#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1)))))) : Bool) : Bool), 1852, (do
        let xs := (BitVec.slice __opcode 22 1)
        let Zm := (BitVec.slice __opcode 16 5)
        let msz := (BitVec.slice __opcode 13 2)
        let Pg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let prfop := (BitVec.slice __opcode 0 4)
        (decode_PRFD_I_P_BZ_S_x32_scaled xs Zm msz Pg Rn prfop)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b100001001#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b010#3 : (BitVec 3))))) : Bool) : Bool), 1853, (do
        let xs := (BitVec.slice __opcode 22 1)
        let Zm := (BitVec.slice __opcode 16 5)
        let U := (BitVec.slice __opcode 14 1)
        let ff := (BitVec.slice __opcode 13 1)
        let Pg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 0 5)
        (decode_LD1H_Z_P_BZ_S_x32_scaled xs Zm U ff Pg Rn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b100001001#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b000#3 : (BitVec 3))))) : Bool) : Bool), 1854, (do
        let xs := (BitVec.slice __opcode 22 1)
        let Zm := (BitVec.slice __opcode 16 5)
        let U := (BitVec.slice __opcode 14 1)
        let ff := (BitVec.slice __opcode 13 1)
        let Pg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 0 5)
        (decode_LD1SH_Z_P_BZ_S_x32_scaled xs Zm U ff Pg Rn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b100001001#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b011#3 : (BitVec 3))))) : Bool) : Bool), 1855, (do
        let xs := (BitVec.slice __opcode 22 1)
        let Zm := (BitVec.slice __opcode 16 5)
        let U := (BitVec.slice __opcode 14 1)
        let ff := (BitVec.slice __opcode 13 1)
        let Pg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 0 5)
        (decode_LDFF1H_Z_P_BZ_S_x32_scaled xs Zm U ff Pg Rn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b100001001#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b001#3 : (BitVec 3))))) : Bool) : Bool), 1856, (do
        let xs := (BitVec.slice __opcode 22 1)
        let Zm := (BitVec.slice __opcode 16 5)
        let U := (BitVec.slice __opcode 14 1)
        let ff := (BitVec.slice __opcode 13 1)
        let Pg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 0 5)
        (decode_LDFF1SH_Z_P_BZ_S_x32_scaled xs Zm U ff Pg Rn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b100001010#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b010#3 : (BitVec 3))))) : Bool) : Bool), 1857, (do
        let xs := (BitVec.slice __opcode 22 1)
        let Zm := (BitVec.slice __opcode 16 5)
        let U := (BitVec.slice __opcode 14 1)
        let ff := (BitVec.slice __opcode 13 1)
        let Pg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 0 5)
        (decode_LD1W_Z_P_BZ_S_x32_scaled xs Zm U ff Pg Rn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 31 23)) == (0b100001010#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b011#3 : (BitVec 3))))) : Bool) : Bool), 1858, (do
        let xs := (BitVec.slice __opcode 22 1)
        let Zm := (BitVec.slice __opcode 16 5)
        let U := (BitVec.slice __opcode 14 1)
        let ff := (BitVec.slice __opcode 13 1)
        let Pg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 0 5)
        (decode_LDFF1W_Z_P_BZ_S_x32_scaled xs Zm U ff Pg Rn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 10) (Sail.BitVec.extractLsb __opcode 31 22)) == (0b1000010110#10 : (BitVec 10))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b000#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 1859, (do
        let imm9h := (BitVec.slice __opcode 16 6)
        let imm9l := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Pt := (BitVec.slice __opcode 0 4)
        (decode_LDR_P_BI__ imm9h imm9l Rn Pt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 10) (Sail.BitVec.extractLsb __opcode 31 22)) == (0b1000010110#10 : (BitVec 10))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b010#3 : (BitVec 3)))) : Bool) : Bool), 1860, (do
        let imm9h := (BitVec.slice __opcode 16 6)
        let imm9l := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let Zt := (BitVec.slice __opcode 0 5)
        (decode_LDR_Z_BI__ imm9h imm9l Rn Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 10) (Sail.BitVec.extractLsb __opcode 31 22)) == (0b1000010111#10 : (BitVec 10))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b000#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 1861, (do
        let imm6 := (BitVec.slice __opcode 16 6)
        let msz := (BitVec.slice __opcode 13 2)
        let Pg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let prfop := (BitVec.slice __opcode 0 4)
        (decode_PRFB_I_P_BI_S imm6 msz Pg Rn prfop)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 10) (Sail.BitVec.extractLsb __opcode 31 22)) == (0b1000010111#10 : (BitVec 10))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b001#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 1862, (do
        let imm6 :=
          (BitVec.slice __opcode 16 6)
        let msz :=
          (BitVec.slice __opcode 13 2)
        let Pg := (BitVec.slice __opcode 10 3)
        let Rn := (BitVec.slice __opcode 5 5)
        let prfop :=
          (BitVec.slice __opcode 0 4)
        (decode_PRFH_I_P_BI_S imm6 msz Pg Rn
          prfop)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 10) (Sail.BitVec.extractLsb __opcode 31 22)) == (0b1000010111#10 : (BitVec 10))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b010#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 1863, (do
        let imm6 :=
          (BitVec.slice __opcode 16 6)
        let msz :=
          (BitVec.slice __opcode 13 2)
        let Pg :=
          (BitVec.slice __opcode 10 3)
        let Rn :=
          (BitVec.slice __opcode 5 5)
        let prfop :=
          (BitVec.slice __opcode 0 4)
        (decode_PRFW_I_P_BI_S imm6 msz Pg
          Rn prfop)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 10) (Sail.BitVec.extractLsb __opcode 31 22)) == (0b1000010111#10 : (BitVec 10))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b011#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 1864, (do
        let imm6 :=
          (BitVec.slice __opcode 16 6)
        let msz :=
          (BitVec.slice __opcode 13 2)
        let Pg :=
          (BitVec.slice __opcode 10 3)
        let Rn :=
          (BitVec.slice __opcode 5 5)
        let prfop :=
          (BitVec.slice __opcode 0 4)
        (decode_PRFD_I_P_BI_S imm6 msz
          Pg Rn prfop)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10000100000#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b110#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 1865, (do
        let msz :=
          (BitVec.slice __opcode
            23 2)
        let Rm :=
          (BitVec.slice __opcode
            16 5)
        let Pg :=
          (BitVec.slice __opcode
            10 3)
        let Rn :=
          (BitVec.slice __opcode 5
            5)
        let prfop :=
          (BitVec.slice __opcode 0
            4)
        (decode_PRFB_I_P_BR_S msz
          Rm Pg Rn prfop)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10000100100#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b110#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 1866, (do
        let msz :=
          (BitVec.slice
            __opcode 23 2)
        let Rm :=
          (BitVec.slice
            __opcode 16 5)
        let Pg :=
          (BitVec.slice
            __opcode 10 3)
        let Rn :=
          (BitVec.slice
            __opcode 5 5)
        let prfop :=
          (BitVec.slice
            __opcode 0 4)
        (decode_PRFH_I_P_BR_S
          msz Rm Pg Rn prfop)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10000101000#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b110#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 1867, (do
        let msz :=
          (BitVec.slice
            __opcode 23 2)
        let Rm :=
          (BitVec.slice
            __opcode 16 5)
        let Pg :=
          (BitVec.slice
            __opcode 10 3)
        let Rn :=
          (BitVec.slice
            __opcode 5 5)
        let prfop :=
          (BitVec.slice
            __opcode 0 4)
        (decode_PRFW_I_P_BR_S
          msz Rm Pg Rn
          prfop)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10000101100#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b110#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 1868, (do
        let msz :=
          (BitVec.slice
            __opcode
            23 2)
        let Rm :=
          (BitVec.slice
            __opcode
            16 5)
        let Pg :=
          (BitVec.slice
            __opcode
            10 3)
        let Rn :=
          (BitVec.slice
            __opcode 5
            5)
        let prfop :=
          (BitVec.slice
            __opcode 0
            4)
        (decode_PRFD_I_P_BR_S
          msz Rm Pg Rn
          prfop)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10000100000#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b111#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 1869, (do
        let msz :=
          (BitVec.slice
            __opcode
            23 2)
        let imm5 :=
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
        let prfop :=
          (BitVec.slice
            __opcode
            0 4)
        (decode_PRFB_I_P_AI_S
          msz imm5
          Pg Zn
          prfop)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10000100100#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b111#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 1870, (do
        let msz :=
          (BitVec.slice
            __opcode
            23
            2)
        let imm5 :=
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
        let prfop :=
          (BitVec.slice
            __opcode
            0
            4)
        (decode_PRFH_I_P_AI_S
          msz
          imm5
          Pg
          Zn
          prfop)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10000101000#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b111#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 1871, (do
        let msz :=
          (BitVec.slice
            __opcode
            23
            2)
        let imm5 :=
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
        let prfop :=
          (BitVec.slice
            __opcode
            0
            4)
        (decode_PRFW_I_P_AI_S
          msz
          imm5
          Pg
          Zn
          prfop)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10000101100#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b111#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 1872, (do
        let msz :=
          (BitVec.slice
            __opcode
            23
            2)
        let imm5 :=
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
        let prfop :=
          (BitVec.slice
            __opcode
            0
            4)
        (decode_PRFD_I_P_AI_S
          msz
          imm5
          Pg
          Zn
          prfop)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10000100001#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b110#3 : (BitVec 3)))) : Bool) : Bool), 1873, (do
        let msz :=
          (BitVec.slice
            __opcode
            23
            2)
        let imm5 :=
          (BitVec.slice
            __opcode
            16
            5)
        let U :=
          (BitVec.slice
            __opcode
            14
            1)
        let ff :=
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
        let Zt :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_LD1B_Z_P_AI_S
          msz
          imm5
          U
          ff
          Pg
          Zn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10000100001#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b100#3 : (BitVec 3)))) : Bool) : Bool), 1874, (do
        let msz :=
          (BitVec.slice
            __opcode
            23
            2)
        let imm5 :=
          (BitVec.slice
            __opcode
            16
            5)
        let U :=
          (BitVec.slice
            __opcode
            14
            1)
        let ff :=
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
        let Zt :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_LD1SB_Z_P_AI_S
          msz
          imm5
          U
          ff
          Pg
          Zn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10000100001#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b111#3 : (BitVec 3)))) : Bool) : Bool), 1875, (do
        let msz :=
          (BitVec.slice
            __opcode
            23
            2)
        let imm5 :=
          (BitVec.slice
            __opcode
            16
            5)
        let U :=
          (BitVec.slice
            __opcode
            14
            1)
        let ff :=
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
        let Zt :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_LDFF1B_Z_P_AI_S
          msz
          imm5
          U
          ff
          Pg
          Zn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10000100001#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b101#3 : (BitVec 3)))) : Bool) : Bool), 1876, (do
        let msz :=
          (BitVec.slice
            __opcode
            23
            2)
        let imm5 :=
          (BitVec.slice
            __opcode
            16
            5)
        let U :=
          (BitVec.slice
            __opcode
            14
            1)
        let ff :=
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
        let Zt :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_LDFF1SB_Z_P_AI_S
          msz
          imm5
          U
          ff
          Pg
          Zn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10000100101#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b110#3 : (BitVec 3)))) : Bool) : Bool), 1877, (do
        let msz :=
          (BitVec.slice
            __opcode
            23
            2)
        let imm5 :=
          (BitVec.slice
            __opcode
            16
            5)
        let U :=
          (BitVec.slice
            __opcode
            14
            1)
        let ff :=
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
        let Zt :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_LD1H_Z_P_AI_S
          msz
          imm5
          U
          ff
          Pg
          Zn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10000100101#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b100#3 : (BitVec 3)))) : Bool) : Bool), 1878, (do
        let msz :=
          (BitVec.slice
            __opcode
            23
            2)
        let imm5 :=
          (BitVec.slice
            __opcode
            16
            5)
        let U :=
          (BitVec.slice
            __opcode
            14
            1)
        let ff :=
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
        let Zt :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_LD1SH_Z_P_AI_S
          msz
          imm5
          U
          ff
          Pg
          Zn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10000100101#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b111#3 : (BitVec 3)))) : Bool) : Bool), 1879, (do
        let msz :=
          (BitVec.slice
            __opcode
            23
            2)
        let imm5 :=
          (BitVec.slice
            __opcode
            16
            5)
        let U :=
          (BitVec.slice
            __opcode
            14
            1)
        let ff :=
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
        let Zt :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_LDFF1H_Z_P_AI_S
          msz
          imm5
          U
          ff
          Pg
          Zn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10000100101#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b101#3 : (BitVec 3)))) : Bool) : Bool), 1880, (do
        let msz :=
          (BitVec.slice
            __opcode
            23
            2)
        let imm5 :=
          (BitVec.slice
            __opcode
            16
            5)
        let U :=
          (BitVec.slice
            __opcode
            14
            1)
        let ff :=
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
        let Zt :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_LDFF1SH_Z_P_AI_S
          msz
          imm5
          U
          ff
          Pg
          Zn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10000101001#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b110#3 : (BitVec 3)))) : Bool) : Bool), 1881, (do
        let msz :=
          (BitVec.slice
            __opcode
            23
            2)
        let imm5 :=
          (BitVec.slice
            __opcode
            16
            5)
        let U :=
          (BitVec.slice
            __opcode
            14
            1)
        let ff :=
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
        let Zt :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_LD1W_Z_P_AI_S
          msz
          imm5
          U
          ff
          Pg
          Zn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10000101001#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b111#3 : (BitVec 3)))) : Bool) : Bool), 1882, (do
        let msz :=
          (BitVec.slice
            __opcode
            23
            2)
        let imm5 :=
          (BitVec.slice
            __opcode
            16
            5)
        let U :=
          (BitVec.slice
            __opcode
            14
            1)
        let ff :=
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
        let Zt :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_LDFF1W_Z_P_AI_S
          msz
          imm5
          U
          ff
          Pg
          Zn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 10) (Sail.BitVec.extractLsb __opcode 31 22)) == (0b1000010001#10 : (BitVec 10))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b100#3 : (BitVec 3)))) : Bool) : Bool), 1883, (do
        let dtypeh :=
          (BitVec.slice
            __opcode
            23
            2)
        let imm6 :=
          (BitVec.slice
            __opcode
            16
            6)
        let dtypel :=
          (BitVec.slice
            __opcode
            13
            2)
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
        (decode_LD1RB_Z_P_BI_U8
          dtypeh
          imm6
          dtypel
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 10) (Sail.BitVec.extractLsb __opcode 31 22)) == (0b1000010001#10 : (BitVec 10))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b101#3 : (BitVec 3)))) : Bool) : Bool), 1884, (do
        let dtypeh :=
          (BitVec.slice
            __opcode
            23
            2)
        let imm6 :=
          (BitVec.slice
            __opcode
            16
            6)
        let dtypel :=
          (BitVec.slice
            __opcode
            13
            2)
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
        (decode_LD1RB_Z_P_BI_U16
          dtypeh
          imm6
          dtypel
          Pg
          Rn
          Zt)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 10) (Sail.BitVec.extractLsb __opcode 31 22)) == (0b1000010001#10 : (BitVec 10))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b110#3 : (BitVec 3)))) : Bool) : Bool), 1885, (do
        let dtypeh :=
          (BitVec.slice
            __opcode
            23
            2)
        let imm6 :=
          (BitVec.slice
            __opcode
            16
            6)
        let dtypel :=
          (BitVec.slice
            __opcode
            13
            2)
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
        (decode_LD1RB_Z_P_BI_U32
          dtypeh
          imm6
          dtypel
          Pg
          Rn
          Zt)
        (pure false))⟩ ]

end
end IsaWitness.Std.Cycle.RegistryV2.Model
