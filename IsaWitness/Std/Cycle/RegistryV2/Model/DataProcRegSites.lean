/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Site
public import ArmFull.Fn.M1049

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.exception

def dataProcRegSites (real : Type) [SailReal real] (__opcode : BitVec 32) : List (Site Unit) := [
    ⟨((((Sail.BitVec.castWidth (m := 21) (Sail.BitVec.extractLsb __opcode 30 10)) == (0b101101011000000001000#21 : (BitVec 21))) : Bool) : Bool), 1, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let sf := (BitVec.slice __opcode 31 1)
        (decode_abs_aarch64_instrs_integer_arithmetic_unary_abs Rd Rn sf))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 10) (Sail.BitVec.extractLsb __opcode 30 21)) == (0b0011010000#10 : (BitVec 10))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000000#6 : (BitVec 6)))) : Bool) : Bool), 6, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let Rm := (BitVec.slice __opcode 16 5)
        let S := (BitVec.slice __opcode 29 1)
        let op := (BitVec.slice __opcode 30 1)
        let sf := (BitVec.slice __opcode 31 1)
        (decode_adc_aarch64_instrs_integer_arithmetic_add_sub_carry Rd Rn Rm S op sf))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 10) (Sail.BitVec.extractLsb __opcode 30 21)) == (0b0111010000#10 : (BitVec 10))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000000#6 : (BitVec 6)))) : Bool) : Bool), 7, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let Rm := (BitVec.slice __opcode 16 5)
        let S := (BitVec.slice __opcode 29 1)
        let op := (BitVec.slice __opcode 30 1)
        let sf := (BitVec.slice __opcode 31 1)
        (decode_adcs_aarch64_instrs_integer_arithmetic_add_sub_carry Rd Rn Rm S op sf))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 10) (Sail.BitVec.extractLsb __opcode 30 21)) == (0b1011010000#10 : (BitVec 10))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000000#6 : (BitVec 6)))) : Bool) : Bool), 8, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let Rm := (BitVec.slice __opcode 16 5)
        let S := (BitVec.slice __opcode 29 1)
        let op := (BitVec.slice __opcode 30 1)
        let sf := (BitVec.slice __opcode 31 1)
        (decode_sbc_aarch64_instrs_integer_arithmetic_add_sub_carry Rd Rn Rm S op sf))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 10) (Sail.BitVec.extractLsb __opcode 30 21)) == (0b1111010000#10 : (BitVec 10))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000000#6 : (BitVec 6)))) : Bool) : Bool), 9, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let Rm := (BitVec.slice __opcode 16 5)
        let S := (BitVec.slice __opcode 29 1)
        let op := (BitVec.slice __opcode 30 1)
        let sf := (BitVec.slice __opcode 31 1)
        (decode_sbcs_aarch64_instrs_integer_arithmetic_add_sub_carry Rd Rn Rm S op sf))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 30 24)) == (0b0001011#7 : (BitVec 7))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1)))) : Bool) : Bool), 14, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let imm6 := (BitVec.slice __opcode 10 6)
        let Rm := (BitVec.slice __opcode 16 5)
        let shift := (BitVec.slice __opcode 22 2)
        let S := (BitVec.slice __opcode 29 1)
        let op := (BitVec.slice __opcode 30 1)
        let sf := (BitVec.slice __opcode 31 1)
        (decode_add_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg
          Rd Rn imm6 Rm shift S op sf))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 30 24)) == (0b0101011#7 : (BitVec 7))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1)))) : Bool) : Bool), 15, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let imm6 := (BitVec.slice __opcode 10 6)
        let Rm := (BitVec.slice __opcode 16 5)
        let shift := (BitVec.slice __opcode 22 2)
        let S := (BitVec.slice __opcode 29 1)
        let op := (BitVec.slice __opcode 30 1)
        let sf := (BitVec.slice __opcode 31 1)
        (decode_adds_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg
          Rd Rn imm6 Rm shift S op sf))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 30 24)) == (0b1001011#7 : (BitVec 7))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1)))) : Bool) : Bool), 16, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let imm6 := (BitVec.slice __opcode 10 6)
        let Rm := (BitVec.slice __opcode 16 5)
        let shift := (BitVec.slice __opcode 22 2)
        let S := (BitVec.slice __opcode 29 1)
        let op := (BitVec.slice __opcode 30 1)
        let sf := (BitVec.slice __opcode 31 1)
        (decode_sub_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg
          Rd Rn imm6 Rm shift S op sf))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 30 24)) == (0b1101011#7 : (BitVec 7))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1)))) : Bool) : Bool), 17, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let imm6 := (BitVec.slice __opcode 10 6)
        let Rm := (BitVec.slice __opcode 16 5)
        let shift := (BitVec.slice __opcode 22 2)
        let S := (BitVec.slice __opcode 29 1)
        let op := (BitVec.slice __opcode 30 1)
        let sf := (BitVec.slice __opcode 31 1)
        (decode_subs_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg
          Rd Rn imm6 Rm shift S op sf))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 10) (Sail.BitVec.extractLsb __opcode 30 21)) == (0b0001011001#10 : (BitVec 10))) : Bool) : Bool), 22, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let imm3 := (BitVec.slice __opcode 10 3)
        let option_name := (BitVec.slice __opcode 13 3)
        let Rm := (BitVec.slice __opcode 16 5)
        let S := (BitVec.slice __opcode 29 1)
        let op := (BitVec.slice __opcode 30 1)
        let sf := (BitVec.slice __opcode 31 1)
        (decode_add_addsub_ext_aarch64_instrs_integer_arithmetic_add_sub_extendedreg
          Rd Rn imm3 option_name Rm S op sf))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 10) (Sail.BitVec.extractLsb __opcode 30 21)) == (0b0101011001#10 : (BitVec 10))) : Bool) : Bool), 23, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let imm3 := (BitVec.slice __opcode 10 3)
        let option_name := (BitVec.slice __opcode 13 3)
        let Rm := (BitVec.slice __opcode 16 5)
        let S := (BitVec.slice __opcode 29 1)
        let op := (BitVec.slice __opcode 30 1)
        let sf := (BitVec.slice __opcode 31 1)
        (decode_adds_addsub_ext_aarch64_instrs_integer_arithmetic_add_sub_extendedreg
          Rd Rn imm3 option_name Rm S op sf))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 10) (Sail.BitVec.extractLsb __opcode 30 21)) == (0b1001011001#10 : (BitVec 10))) : Bool) : Bool), 24, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let imm3 := (BitVec.slice __opcode 10 3)
        let option_name := (BitVec.slice __opcode 13 3)
        let Rm := (BitVec.slice __opcode 16 5)
        let S := (BitVec.slice __opcode 29 1)
        let op := (BitVec.slice __opcode 30 1)
        let sf := (BitVec.slice __opcode 31 1)
        (decode_sub_addsub_ext_aarch64_instrs_integer_arithmetic_add_sub_extendedreg
          Rd Rn imm3 option_name Rm S op sf))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 10) (Sail.BitVec.extractLsb __opcode 30 21)) == (0b1101011001#10 : (BitVec 10))) : Bool) : Bool), 25, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let imm3 := (BitVec.slice __opcode 10 3)
        let option_name :=
          (BitVec.slice __opcode 13 3)
        let Rm := (BitVec.slice __opcode 16 5)
        let S := (BitVec.slice __opcode 29 1)
        let op := (BitVec.slice __opcode 30 1)
        let sf := (BitVec.slice __opcode 31 1)
        (decode_subs_addsub_ext_aarch64_instrs_integer_arithmetic_add_sub_extendedreg
          Rd Rn imm3 option_name Rm S op sf))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 30 24)) == (0b0001010#7 : (BitVec 7))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1)))) : Bool) : Bool), 48, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let imm6 := (BitVec.slice __opcode 10 6)
        let Rm := (BitVec.slice __opcode 16 5)
        let N := (BitVec.slice __opcode 21 1)
        let shift := (BitVec.slice __opcode 22 2)
        let opc := (BitVec.slice __opcode 29 2)
        let sf := (BitVec.slice __opcode 31 1)
        (decode_and_log_shift_aarch64_instrs_integer_logical_shiftedreg
          Rd Rn imm6 Rm N shift opc sf))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 30 24)) == (0b1101010#7 : (BitVec 7))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1)))) : Bool) : Bool), 49, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let imm6 :=
          (BitVec.slice __opcode 10 6)
        let Rm := (BitVec.slice __opcode 16 5)
        let N := (BitVec.slice __opcode 21 1)
        let shift :=
          (BitVec.slice __opcode 22 2)
        let opc :=
          (BitVec.slice __opcode 29 2)
        let sf := (BitVec.slice __opcode 31 1)
        (decode_ands_log_shift_aarch64_instrs_integer_logical_shiftedreg
          Rd Rn imm6 Rm N shift opc sf))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 30 24)) == (0b0001010#7 : (BitVec 7))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1)))) : Bool) : Bool), 50, (do
        let Rd :=
          (BitVec.slice __opcode 0 5)
        let Rn :=
          (BitVec.slice __opcode 5 5)
        let imm6 :=
          (BitVec.slice __opcode 10 6)
        let Rm :=
          (BitVec.slice __opcode 16 5)
        let N :=
          (BitVec.slice __opcode 21 1)
        let shift :=
          (BitVec.slice __opcode 22 2)
        let opc :=
          (BitVec.slice __opcode 29 2)
        let sf :=
          (BitVec.slice __opcode 31 1)
        (decode_bic_log_shift_aarch64_instrs_integer_logical_shiftedreg
          Rd Rn imm6 Rm N shift opc sf))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 30 24)) == (0b1101010#7 : (BitVec 7))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1)))) : Bool) : Bool), 51, (do
        let Rd :=
          (BitVec.slice __opcode 0 5)
        let Rn :=
          (BitVec.slice __opcode 5 5)
        let imm6 :=
          (BitVec.slice __opcode 10 6)
        let Rm :=
          (BitVec.slice __opcode 16 5)
        let N :=
          (BitVec.slice __opcode 21 1)
        let shift :=
          (BitVec.slice __opcode 22 2)
        let opc :=
          (BitVec.slice __opcode 29 2)
        let sf :=
          (BitVec.slice __opcode 31 1)
        (decode_bics_aarch64_instrs_integer_logical_shiftedreg
          Rd Rn imm6 Rm N shift opc sf))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 30 24)) == (0b1001010#7 : (BitVec 7))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1)))) : Bool) : Bool), 52, (do
        let Rd :=
          (BitVec.slice __opcode 0
            5)
        let Rn :=
          (BitVec.slice __opcode 5
            5)
        let imm6 :=
          (BitVec.slice __opcode
            10 6)
        let Rm :=
          (BitVec.slice __opcode
            16 5)
        let N :=
          (BitVec.slice __opcode
            21 1)
        let shift :=
          (BitVec.slice __opcode
            22 2)
        let opc :=
          (BitVec.slice __opcode
            29 2)
        let sf :=
          (BitVec.slice __opcode
            31 1)
        (decode_eon_aarch64_instrs_integer_logical_shiftedreg
          Rd Rn imm6 Rm N shift
          opc sf))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 30 24)) == (0b1001010#7 : (BitVec 7))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1)))) : Bool) : Bool), 53, (do
        let Rd :=
          (BitVec.slice
            __opcode 0 5)
        let Rn :=
          (BitVec.slice
            __opcode 5 5)
        let imm6 :=
          (BitVec.slice
            __opcode 10 6)
        let Rm :=
          (BitVec.slice
            __opcode 16 5)
        let N :=
          (BitVec.slice
            __opcode 21 1)
        let shift :=
          (BitVec.slice
            __opcode 22 2)
        let opc :=
          (BitVec.slice
            __opcode 29 2)
        let sf :=
          (BitVec.slice
            __opcode 31 1)
        (decode_eor_log_shift_aarch64_instrs_integer_logical_shiftedreg
          Rd Rn imm6 Rm N
          shift opc sf))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 30 24)) == (0b0101010#7 : (BitVec 7))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1)))) : Bool) : Bool), 54, (do
        let Rd :=
          (BitVec.slice
            __opcode 0 5)
        let Rn :=
          (BitVec.slice
            __opcode 5 5)
        let imm6 :=
          (BitVec.slice
            __opcode 10 6)
        let Rm :=
          (BitVec.slice
            __opcode 16 5)
        let N :=
          (BitVec.slice
            __opcode 21 1)
        let shift :=
          (BitVec.slice
            __opcode 22 2)
        let opc :=
          (BitVec.slice
            __opcode 29 2)
        let sf :=
          (BitVec.slice
            __opcode 31 1)
        (decode_orn_log_shift_aarch64_instrs_integer_logical_shiftedreg
          Rd Rn imm6 Rm N
          shift opc sf))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 30 24)) == (0b0101010#7 : (BitVec 7))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1)))) : Bool) : Bool), 55, (do
        let Rd :=
          (BitVec.slice
            __opcode 0
            5)
        let Rn :=
          (BitVec.slice
            __opcode 5
            5)
        let imm6 :=
          (BitVec.slice
            __opcode
            10 6)
        let Rm :=
          (BitVec.slice
            __opcode
            16 5)
        let N :=
          (BitVec.slice
            __opcode
            21 1)
        let shift :=
          (BitVec.slice
            __opcode
            22 2)
        let opc :=
          (BitVec.slice
            __opcode
            29 2)
        let sf :=
          (BitVec.slice
            __opcode
            31 1)
        (decode_orr_log_shift_aarch64_instrs_integer_logical_shiftedreg
          Rd Rn imm6
          Rm N shift
          opc sf))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 10) (Sail.BitVec.extractLsb __opcode 30 21)) == (0b0011010110#10 : (BitVec 10))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001010#6 : (BitVec 6)))) : Bool) : Bool), 56, (do
        let Rd :=
          (BitVec.slice
            __opcode
            0 5)
        let Rn :=
          (BitVec.slice
            __opcode
            5 5)
        let op2 :=
          (BitVec.slice
            __opcode
            10 2)
        let Rm :=
          (BitVec.slice
            __opcode
            16 5)
        let sf :=
          (BitVec.slice
            __opcode
            31 1)
        (decode_asrv_aarch64_instrs_integer_shift_variable
          Rd Rn
          op2 Rm
          sf))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 10) (Sail.BitVec.extractLsb __opcode 30 21)) == (0b0011010110#10 : (BitVec 10))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001000#6 : (BitVec 6)))) : Bool) : Bool), 57, (do
        let Rd :=
          (BitVec.slice
            __opcode
            0
            5)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let op2 :=
          (BitVec.slice
            __opcode
            10
            2)
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
        let sf :=
          (BitVec.slice
            __opcode
            31
            1)
        (decode_lslv_aarch64_instrs_integer_shift_variable
          Rd
          Rn
          op2
          Rm
          sf))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 10) (Sail.BitVec.extractLsb __opcode 30 21)) == (0b0011010110#10 : (BitVec 10))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001001#6 : (BitVec 6)))) : Bool) : Bool), 58, (do
        let Rd :=
          (BitVec.slice
            __opcode
            0
            5)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let op2 :=
          (BitVec.slice
            __opcode
            10
            2)
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
        let sf :=
          (BitVec.slice
            __opcode
            31
            1)
        (decode_lsrv_aarch64_instrs_integer_shift_variable
          Rd
          Rn
          op2
          Rm
          sf))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 10) (Sail.BitVec.extractLsb __opcode 30 21)) == (0b0011010110#10 : (BitVec 10))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001011#6 : (BitVec 6)))) : Bool) : Bool), 59, (do
        let Rd :=
          (BitVec.slice
            __opcode
            0
            5)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let op2 :=
          (BitVec.slice
            __opcode
            10
            2)
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
        let sf :=
          (BitVec.slice
            __opcode
            31
            1)
        (decode_rorv_aarch64_instrs_integer_shift_variable
          Rd
          Rn
          op2
          Rm
          sf))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 18) (Sail.BitVec.extractLsb __opcode 31 14)) == (0b110110101100000100#18 : (BitVec 18))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b110#3 : (BitVec 3)))) : Bool) : Bool), 60, (do
        let Rd :=
          (BitVec.slice
            __opcode
            0
            5)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let Z :=
          (BitVec.slice
            __opcode
            13
            1)
        (decode_autda_aarch64_instrs_integer_pac_autda_dp_1src
          Rd
          Rn
          Z))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 18) (Sail.BitVec.extractLsb __opcode 31 14)) == (0b110110101100000100#18 : (BitVec 18))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b111#3 : (BitVec 3)))) : Bool) : Bool), 61, (do
        let Rd :=
          (BitVec.slice
            __opcode
            0
            5)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let Z :=
          (BitVec.slice
            __opcode
            13
            1)
        (decode_autdb_aarch64_instrs_integer_pac_autdb_dp_1src
          Rd
          Rn
          Z))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 18) (Sail.BitVec.extractLsb __opcode 31 14)) == (0b110110101100000100#18 : (BitVec 18))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b100#3 : (BitVec 3)))) : Bool) : Bool), 62, (do
        let Rd :=
          (BitVec.slice
            __opcode
            0
            5)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let Z :=
          (BitVec.slice
            __opcode
            13
            1)
        (decode_autia_aarch64_instrs_integer_pac_autia_dp_1src
          Rd
          Rn
          Z))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 18) (Sail.BitVec.extractLsb __opcode 31 14)) == (0b110110101100000100#18 : (BitVec 18))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b101#3 : (BitVec 3)))) : Bool) : Bool), 64, (do
        let Rd :=
          (BitVec.slice
            __opcode
            0
            5)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let Z :=
          (BitVec.slice
            __opcode
            13
            1)
        (decode_autib_aarch64_instrs_integer_pac_autib_dp_1src
          Rd
          Rn
          Z))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 10) (Sail.BitVec.extractLsb __opcode 30 21)) == (0b0111010010#10 : (BitVec 10))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b00#2 : (BitVec 2))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 119, (do
        let nzcv :=
          (BitVec.slice
            __opcode
            0
            4)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let cond :=
          (BitVec.slice
            __opcode
            12
            4)
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
        let op :=
          (BitVec.slice
            __opcode
            30
            1)
        let sf :=
          (BitVec.slice
            __opcode
            31
            1)
        (decode_ccmn_reg_aarch64_instrs_integer_conditional_compare_register
          nzcv
          Rn
          cond
          Rm
          op
          sf))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 10) (Sail.BitVec.extractLsb __opcode 30 21)) == (0b1111010010#10 : (BitVec 10))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b00#2 : (BitVec 2))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 120, (do
        let nzcv :=
          (BitVec.slice
            __opcode
            0
            4)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let cond :=
          (BitVec.slice
            __opcode
            12
            4)
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
        let op :=
          (BitVec.slice
            __opcode
            30
            1)
        let sf :=
          (BitVec.slice
            __opcode
            31
            1)
        (decode_ccmp_reg_aarch64_instrs_integer_conditional_compare_register
          nzcv
          Rn
          cond
          Rm
          op
          sf))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 10) (Sail.BitVec.extractLsb __opcode 30 21)) == (0b0111010010#10 : (BitVec 10))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b10#2 : (BitVec 2))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 121, (do
        let nzcv :=
          (BitVec.slice
            __opcode
            0
            4)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let cond :=
          (BitVec.slice
            __opcode
            12
            4)
        let imm5 :=
          (BitVec.slice
            __opcode
            16
            5)
        let op :=
          (BitVec.slice
            __opcode
            30
            1)
        let sf :=
          (BitVec.slice
            __opcode
            31
            1)
        (decode_ccmn_imm_aarch64_instrs_integer_conditional_compare_immediate
          nzcv
          Rn
          cond
          imm5
          op
          sf))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 10) (Sail.BitVec.extractLsb __opcode 30 21)) == (0b1111010010#10 : (BitVec 10))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b10#2 : (BitVec 2))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 122, (do
        let nzcv :=
          (BitVec.slice
            __opcode
            0
            4)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let cond :=
          (BitVec.slice
            __opcode
            12
            4)
        let imm5 :=
          (BitVec.slice
            __opcode
            16
            5)
        let op :=
          (BitVec.slice
            __opcode
            30
            1)
        let sf :=
          (BitVec.slice
            __opcode
            31
            1)
        (decode_ccmp_imm_aarch64_instrs_integer_conditional_compare_immediate
          nzcv
          Rn
          cond
          imm5
          op
          sf))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 21) (Sail.BitVec.extractLsb __opcode 30 10)) == (0b101101011000000000101#21 : (BitVec 21))) : Bool) : Bool), 127, (do
        let Rd :=
          (BitVec.slice
            __opcode
            0
            5)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let op :=
          (BitVec.slice
            __opcode
            10
            1)
        let sf :=
          (BitVec.slice
            __opcode
            31
            1)
        (decode_cls_int_aarch64_instrs_integer_arithmetic_cnt
          Rd
          Rn
          op
          sf))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 21) (Sail.BitVec.extractLsb __opcode 30 10)) == (0b101101011000000000100#21 : (BitVec 21))) : Bool) : Bool), 128, (do
        let Rd :=
          (BitVec.slice
            __opcode
            0
            5)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let op :=
          (BitVec.slice
            __opcode
            10
            1)
        let sf :=
          (BitVec.slice
            __opcode
            31
            1)
        (decode_clz_int_aarch64_instrs_integer_arithmetic_cnt
          Rd
          Rn
          op
          sf))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 21) (Sail.BitVec.extractLsb __opcode 30 10)) == (0b101101011000000000111#21 : (BitVec 21))) : Bool) : Bool), 151, (do
        let Rd :=
          (BitVec.slice
            __opcode
            0
            5)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let sf :=
          (BitVec.slice
            __opcode
            31
            1)
        (decode_cnt_aarch64_instrs_integer_arithmetic_unary_cnt
          Rd
          Rn
          sf))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 10) (Sail.BitVec.extractLsb __opcode 30 21)) == (0b0011010110#10 : (BitVec 10))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0x4#4 : (BitVec 4)))) : Bool) : Bool), 185, (do
        let Rd :=
          (BitVec.slice
            __opcode
            0
            5)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let sz :=
          (BitVec.slice
            __opcode
            10
            2)
        let C :=
          (BitVec.slice
            __opcode
            12
            1)
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
        let sf :=
          (BitVec.slice
            __opcode
            31
            1)
        (decode_crc32_aarch64_instrs_integer_crc
          Rd
          Rn
          sz
          C
          Rm
          sf))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 10) (Sail.BitVec.extractLsb __opcode 30 21)) == (0b0011010110#10 : (BitVec 10))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0x5#4 : (BitVec 4)))) : Bool) : Bool), 186, (do
        let Rd :=
          (BitVec.slice
            __opcode
            0
            5)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let sz :=
          (BitVec.slice
            __opcode
            10
            2)
        let C :=
          (BitVec.slice
            __opcode
            12
            1)
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
        let sf :=
          (BitVec.slice
            __opcode
            31
            1)
        (decode_crc32c_aarch64_instrs_integer_crc
          Rd
          Rn
          sz
          C
          Rm
          sf))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 10) (Sail.BitVec.extractLsb __opcode 30 21)) == (0b0011010100#10 : (BitVec 10))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b00#2 : (BitVec 2)))) : Bool) : Bool), 187, (do
        let Rd :=
          (BitVec.slice
            __opcode
            0
            5)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let o2 :=
          (BitVec.slice
            __opcode
            10
            1)
        let cond :=
          (BitVec.slice
            __opcode
            12
            4)
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
        let op :=
          (BitVec.slice
            __opcode
            30
            1)
        let sf :=
          (BitVec.slice
            __opcode
            31
            1)
        (decode_csel_aarch64_instrs_integer_conditional_select
          Rd
          Rn
          o2
          cond
          Rm
          op
          sf))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 10) (Sail.BitVec.extractLsb __opcode 30 21)) == (0b0011010100#10 : (BitVec 10))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b01#2 : (BitVec 2)))) : Bool) : Bool), 188, (do
        let Rd :=
          (BitVec.slice
            __opcode
            0
            5)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let o2 :=
          (BitVec.slice
            __opcode
            10
            1)
        let cond :=
          (BitVec.slice
            __opcode
            12
            4)
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
        let op :=
          (BitVec.slice
            __opcode
            30
            1)
        let sf :=
          (BitVec.slice
            __opcode
            31
            1)
        (decode_csinc_aarch64_instrs_integer_conditional_select
          Rd
          Rn
          o2
          cond
          Rm
          op
          sf))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 10) (Sail.BitVec.extractLsb __opcode 30 21)) == (0b1011010100#10 : (BitVec 10))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b00#2 : (BitVec 2)))) : Bool) : Bool), 189, (do
        let Rd :=
          (BitVec.slice
            __opcode
            0
            5)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let o2 :=
          (BitVec.slice
            __opcode
            10
            1)
        let cond :=
          (BitVec.slice
            __opcode
            12
            4)
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
        let op :=
          (BitVec.slice
            __opcode
            30
            1)
        let sf :=
          (BitVec.slice
            __opcode
            31
            1)
        (decode_csinv_aarch64_instrs_integer_conditional_select
          Rd
          Rn
          o2
          cond
          Rm
          op
          sf))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 10) (Sail.BitVec.extractLsb __opcode 30 21)) == (0b1011010100#10 : (BitVec 10))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b01#2 : (BitVec 2)))) : Bool) : Bool), 190, (do
        let Rd :=
          (BitVec.slice
            __opcode
            0
            5)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let o2 :=
          (BitVec.slice
            __opcode
            10
            1)
        let cond :=
          (BitVec.slice
            __opcode
            12
            4)
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
        let op :=
          (BitVec.slice
            __opcode
            30
            1)
        let sf :=
          (BitVec.slice
            __opcode
            31
            1)
        (decode_csneg_aarch64_instrs_integer_conditional_select
          Rd
          Rn
          o2
          cond
          Rm
          op
          sf))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 21) (Sail.BitVec.extractLsb __opcode 30 10)) == (0b101101011000000000110#21 : (BitVec 21))) : Bool) : Bool), 191, (do
        let Rd :=
          (BitVec.slice
            __opcode
            0
            5)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let sf :=
          (BitVec.slice
            __opcode
            31
            1)
        (decode_ctz_aarch64_instrs_integer_arithmetic_unary_ctz
          Rd
          Rn
          sf))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10011010110#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000101#6 : (BitVec 6)))) : Bool) : Bool), 477, (do
        let Xd :=
          (BitVec.slice
            __opcode
            0
            5)
        let Xn :=
          (BitVec.slice
            __opcode
            5
            5)
        let Xm :=
          (BitVec.slice
            __opcode
            16
            5)
        (decode_gmi_aarch64_instrs_integer_tags_mcinserttagmask
          Xd
          Xn
          Xm))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10011010110#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000100#6 : (BitVec 6)))) : Bool) : Bool), 482, (do
        let Xd :=
          (BitVec.slice
            __opcode
            0
            5)
        let Xn :=
          (BitVec.slice
            __opcode
            5
            5)
        let Xm :=
          (BitVec.slice
            __opcode
            16
            5)
        (decode_irg_aarch64_instrs_integer_tags_mcinsertrandomtag
          Xd
          Xn
          Xm))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 10) (Sail.BitVec.extractLsb __opcode 30 21)) == (0b0011011000#10 : (BitVec 10))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1)))) : Bool) : Bool), 690, (do
        let Rd :=
          (BitVec.slice
            __opcode
            0
            5)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let Ra :=
          (BitVec.slice
            __opcode
            10
            5)
        let o0 :=
          (BitVec.slice
            __opcode
            15
            1)
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
        let sf :=
          (BitVec.slice
            __opcode
            31
            1)
        (decode_madd_aarch64_instrs_integer_arithmetic_mul_uniform_add_sub
          Rd
          Rn
          Ra
          o0
          Rm
          sf))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 10) (Sail.BitVec.extractLsb __opcode 30 21)) == (0b0011011000#10 : (BitVec 10))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (1#1 : (BitVec 1)))) : Bool) : Bool), 691, (do
        let Rd :=
          (BitVec.slice
            __opcode
            0
            5)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let Ra :=
          (BitVec.slice
            __opcode
            10
            5)
        let o0 :=
          (BitVec.slice
            __opcode
            15
            1)
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
        let sf :=
          (BitVec.slice
            __opcode
            31
            1)
        (decode_msub_aarch64_instrs_integer_arithmetic_mul_uniform_add_sub
          Rd
          Rn
          Ra
          o0
          Rm
          sf))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 18) (Sail.BitVec.extractLsb __opcode 31 14)) == (0b110110101100000100#18 : (BitVec 18))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b010#3 : (BitVec 3)))) : Bool) : Bool), 708, (do
        let Rd :=
          (BitVec.slice
            __opcode
            0
            5)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let Z :=
          (BitVec.slice
            __opcode
            13
            1)
        (decode_pacda_aarch64_instrs_integer_pac_pacda_dp_1src
          Rd
          Rn
          Z))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 18) (Sail.BitVec.extractLsb __opcode 31 14)) == (0b110110101100000100#18 : (BitVec 18))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b011#3 : (BitVec 3)))) : Bool) : Bool), 709, (do
        let Rd :=
          (BitVec.slice
            __opcode
            0
            5)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let Z :=
          (BitVec.slice
            __opcode
            13
            1)
        (decode_pacdb_aarch64_instrs_integer_pac_pacdb_dp_1src
          Rd
          Rn
          Z))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10011010110#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b001100#6 : (BitVec 6)))) : Bool) : Bool), 710, (do
        let Rd :=
          (BitVec.slice
            __opcode
            0
            5)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
        (decode_pacga_aarch64_instrs_integer_pac_pacga_dp_2src
          Rd
          Rn
          Rm))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 18) (Sail.BitVec.extractLsb __opcode 31 14)) == (0b110110101100000100#18 : (BitVec 18))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b000#3 : (BitVec 3)))) : Bool) : Bool), 711, (do
        let Rd :=
          (BitVec.slice
            __opcode
            0
            5)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let Z :=
          (BitVec.slice
            __opcode
            13
            1)
        (decode_pacia_aarch64_instrs_integer_pac_pacia_dp_1src
          Rd
          Rn
          Z))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 18) (Sail.BitVec.extractLsb __opcode 31 14)) == (0b110110101100000100#18 : (BitVec 18))) && ((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 12 10)) == (0b001#3 : (BitVec 3)))) : Bool) : Bool), 713, (do
        let Rd :=
          (BitVec.slice
            __opcode
            0
            5)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let Z :=
          (BitVec.slice
            __opcode
            13
            1)
        (decode_pacib_aarch64_instrs_integer_pac_pacib_dp_1src
          Rd
          Rn
          Z))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 21) (Sail.BitVec.extractLsb __opcode 30 10)) == (0b101101011000000000000#21 : (BitVec 21))) : Bool) : Bool), 719, (do
        let Rd :=
          (BitVec.slice
            __opcode
            0
            5)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let sf :=
          (BitVec.slice
            __opcode
            31
            1)
        (decode_rbit_int_aarch64_instrs_integer_arithmetic_rbit
          Rd
          Rn
          sf))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 20) (Sail.BitVec.extractLsb __opcode 30 11)) == (0xB5801#20 : (BitVec 20))) : Bool) : Bool), 736, (do
        let Rd :=
          (BitVec.slice
            __opcode
            0
            5)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let opc :=
          (BitVec.slice
            __opcode
            10
            2)
        let sf :=
          (BitVec.slice
            __opcode
            31
            1)
        (decode_rev_aarch64_instrs_integer_arithmetic_rev
          Rd
          Rn
          opc
          sf))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 21) (Sail.BitVec.extractLsb __opcode 30 10)) == (0b101101011000000000001#21 : (BitVec 21))) : Bool) : Bool), 737, (do
        let Rd :=
          (BitVec.slice
            __opcode
            0
            5)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let opc :=
          (BitVec.slice
            __opcode
            10
            2)
        let sf :=
          (BitVec.slice
            __opcode
            31
            1)
        (decode_rev16_int_aarch64_instrs_integer_arithmetic_rev
          Rd
          Rn
          opc
          sf))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b1101101011000000000010#22 : (BitVec 22))) : Bool) : Bool), 738, (do
        let Rd :=
          (BitVec.slice
            __opcode
            0
            5)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let opc :=
          (BitVec.slice
            __opcode
            10
            2)
        let sf :=
          (BitVec.slice
            __opcode
            31
            1)
        (decode_rev32_int_aarch64_instrs_integer_arithmetic_rev
          Rd
          Rn
          opc
          sf))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10111010000#11 : (BitVec 11))) && (((Sail.BitVec.castWidth (m := 5) (Sail.BitVec.extractLsb __opcode 14 10)) == (0b00001#5 : (BitVec 5))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 742, (do
        let mask :=
          (BitVec.slice
            __opcode
            0
            4)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let imm6 :=
          (BitVec.slice
            __opcode
            15
            6)
        let sf :=
          (BitVec.slice
            __opcode
            31
            1)
        (decode_rmif_aarch64_instrs_integer_flags_rmif
          mask
          Rn
          imm6
          sf))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 10) (Sail.BitVec.extractLsb __opcode 30 21)) == (0b0011010110#10 : (BitVec 10))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000011#6 : (BitVec 6)))) : Bool) : Bool), 781, (do
        let Rd :=
          (BitVec.slice
            __opcode
            0
            5)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let o1 :=
          (BitVec.slice
            __opcode
            10
            1)
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
        let sf :=
          (BitVec.slice
            __opcode
            31
            1)
        (decode_sdiv_aarch64_instrs_integer_arithmetic_div (real := real)
          Rd
          Rn
          o1
          Rm
          sf))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 10) (Sail.BitVec.extractLsb __opcode 30 21)) == (0b0011010110#10 : (BitVec 10))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000010#6 : (BitVec 6)))) : Bool) : Bool), 782, (do
        let Rd :=
          (BitVec.slice
            __opcode
            0
            5)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let o1 :=
          (BitVec.slice
            __opcode
            10
            1)
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
        let sf :=
          (BitVec.slice
            __opcode
            31
            1)
        (decode_udiv_aarch64_instrs_integer_arithmetic_div (real := real)
          Rd
          Rn
          o1
          Rm
          sf))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 17) (Sail.BitVec.extractLsb __opcode 31 15)) == (0b00111010000000000#17 : (BitVec 17))) && (((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 13 10)) == (0x2#4 : (BitVec 4))) && ((Sail.BitVec.castWidth (m := 5) (Sail.BitVec.extractLsb __opcode 4 0)) == (0b01101#5 : (BitVec 5))))) : Bool) : Bool), 791, (do
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let sz :=
          (BitVec.slice
            __opcode
            14
            1)
        let sf :=
          (BitVec.slice
            __opcode
            31
            1)
        (decode_setf_aarch64_instrs_integer_flags_setf
          Rn
          sz
          sf))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10011011001#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1)))) : Bool) : Bool), 828, (do
        let Rd :=
          (BitVec.slice
            __opcode
            0
            5)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let Ra :=
          (BitVec.slice
            __opcode
            10
            5)
        let o0 :=
          (BitVec.slice
            __opcode
            15
            1)
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
        let U :=
          (BitVec.slice
            __opcode
            23
            1)
        (decode_smaddl_aarch64_instrs_integer_arithmetic_mul_widening_32_64
          Rd
          Rn
          Ra
          o0
          Rm
          U))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10011011001#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (1#1 : (BitVec 1)))) : Bool) : Bool), 829, (do
        let Rd :=
          (BitVec.slice
            __opcode
            0
            5)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let Ra :=
          (BitVec.slice
            __opcode
            10
            5)
        let o0 :=
          (BitVec.slice
            __opcode
            15
            1)
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
        let U :=
          (BitVec.slice
            __opcode
            23
            1)
        (decode_smsubl_aarch64_instrs_integer_arithmetic_mul_widening_32_64
          Rd
          Rn
          Ra
          o0
          Rm
          U))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10011011101#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1)))) : Bool) : Bool), 830, (do
        let Rd :=
          (BitVec.slice
            __opcode
            0
            5)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let Ra :=
          (BitVec.slice
            __opcode
            10
            5)
        let o0 :=
          (BitVec.slice
            __opcode
            15
            1)
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
        let U :=
          (BitVec.slice
            __opcode
            23
            1)
        (decode_umaddl_aarch64_instrs_integer_arithmetic_mul_widening_32_64
          Rd
          Rn
          Ra
          o0
          Rm
          U))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10011011101#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (1#1 : (BitVec 1)))) : Bool) : Bool), 831, (do
        let Rd :=
          (BitVec.slice
            __opcode
            0
            5)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let Ra :=
          (BitVec.slice
            __opcode
            10
            5)
        let o0 :=
          (BitVec.slice
            __opcode
            15
            1)
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
        let U :=
          (BitVec.slice
            __opcode
            23
            1)
        (decode_umsubl_aarch64_instrs_integer_arithmetic_mul_widening_32_64
          Rd
          Rn
          Ra
          o0
          Rm
          U))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 10) (Sail.BitVec.extractLsb __opcode 30 21)) == (0b0011010110#10 : (BitVec 10))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b011000#6 : (BitVec 6)))) : Bool) : Bool), 833, (do
        let Rd :=
          (BitVec.slice
            __opcode
            0
            5)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
        let sf :=
          (BitVec.slice
            __opcode
            31
            1)
        (decode_smax_reg_aarch64_instrs_integer_arithmetic_max_min_smax_reg
          Rd
          Rn
          Rm
          sf))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 10) (Sail.BitVec.extractLsb __opcode 30 21)) == (0b0011010110#10 : (BitVec 10))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b011010#6 : (BitVec 6)))) : Bool) : Bool), 848, (do
        let Rd :=
          (BitVec.slice
            __opcode
            0
            5)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
        let sf :=
          (BitVec.slice
            __opcode
            31
            1)
        (decode_smin_reg_aarch64_instrs_integer_arithmetic_max_min_smin_reg
          Rd
          Rn
          Rm
          sf))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10011011010#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b011111#6 : (BitVec 6)))) : Bool) : Bool), 861, (do
        let Rd :=
          (BitVec.slice
            __opcode
            0
            5)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let Ra :=
          (BitVec.slice
            __opcode
            10
            5)
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
        let U :=
          (BitVec.slice
            __opcode
            23
            1)
        if (((((((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                         __opcode
                         10)])) != 1#1) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                         __opcode
                         11)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                       __opcode
                       12)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                     __opcode
                     13)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                   __opcode
                   14)])) != 1#1)) : Bool)
        then
          sailThrow ((Error_ConstrainedUnpredictable
            ()))
        else
          (do
            (decode_smulh_aarch64_instrs_integer_arithmetic_mul_widening_64_128hi
              Rd
              Rn
              Ra
              Rm
              U)))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10011011110#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b011111#6 : (BitVec 6)))) : Bool) : Bool), 862, (do
        let Rd :=
          (BitVec.slice
            __opcode
            0
            5)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let Ra :=
          (BitVec.slice
            __opcode
            10
            5)
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
        let U :=
          (BitVec.slice
            __opcode
            23
            1)
        if (((((((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                         __opcode
                         10)])) != 1#1) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                         __opcode
                         11)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                       __opcode
                       12)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                     __opcode
                     13)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                   __opcode
                   14)])) != 1#1)) : Bool)
        then
          sailThrow ((Error_ConstrainedUnpredictable
            ()))
        else
          (do
            (decode_umulh_aarch64_instrs_integer_arithmetic_mul_widening_64_128hi
              Rd
              Rn
              Ra
              Rm
              U)))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10011010110#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000000#6 : (BitVec 6)))) : Bool) : Bool), 991, (do
        let Xd :=
          (BitVec.slice
            __opcode
            0
            5)
        let Xn :=
          (BitVec.slice
            __opcode
            5
            5)
        let Xm :=
          (BitVec.slice
            __opcode
            16
            5)
        (decode_subp_aarch64_instrs_integer_arithmetic_pointer_mcsubtracttaggedaddress
          Xd
          Xn
          Xm))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b10111010110#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000000#6 : (BitVec 6)))) : Bool) : Bool), 992, (do
        let Xd :=
          (BitVec.slice
            __opcode
            0
            5)
        let Xn :=
          (BitVec.slice
            __opcode
            5
            5)
        let Xm :=
          (BitVec.slice
            __opcode
            16
            5)
        (decode_subps_aarch64_instrs_integer_arithmetic_pointer_mcsubtracttaggedaddresssetflags
          Xd
          Xn
          Xm))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 10) (Sail.BitVec.extractLsb __opcode 30 21)) == (0b0011010110#10 : (BitVec 10))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b011001#6 : (BitVec 6)))) : Bool) : Bool), 1019, (do
        let Rd :=
          (BitVec.slice
            __opcode
            0
            5)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
        let sf :=
          (BitVec.slice
            __opcode
            31
            1)
        (decode_umax_reg_aarch64_instrs_integer_arithmetic_max_min_umax_reg
          Rd
          Rn
          Rm
          sf))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 10) (Sail.BitVec.extractLsb __opcode 30 21)) == (0b0011010110#10 : (BitVec 10))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b011011#6 : (BitVec 6)))) : Bool) : Bool), 1020, (do
        let Rd :=
          (BitVec.slice
            __opcode
            0
            5)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let Rm :=
          (BitVec.slice
            __opcode
            16
            5)
        let sf :=
          (BitVec.slice
            __opcode
            31
            1)
        (decode_umin_reg_aarch64_instrs_integer_arithmetic_max_min_umin_reg
          Rd
          Rn
          Rm
          sf))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 21) (Sail.BitVec.extractLsb __opcode 31 11)) == (0b110110101100000101000#21 : (BitVec 21))) && ((Sail.BitVec.castWidth (m := 5) (Sail.BitVec.extractLsb __opcode 9 5)) == (0b11111#5 : (BitVec 5)))) : Bool) : Bool), 1032, (do
        let Rd :=
          (BitVec.slice
            __opcode
            0
            5)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let D :=
          (BitVec.slice
            __opcode
            10
            1)
        (decode_xpac_aarch64_instrs_integer_pac_strip_dp_1src
          Rd
          Rn
          D))⟩ ]

end
end IsaWitness.Std.Cycle.RegistryV2.Model
