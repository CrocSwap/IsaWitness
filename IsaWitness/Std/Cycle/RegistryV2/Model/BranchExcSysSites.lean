/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Site
public import ArmFull.Fn.M1553

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.exception

def branchExcSysSites (__opcode : BitVec 32) : List (Site Unit) := [
    ⟨(((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b1101010100000011001000#22 : (BitVec 22))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 8 6)) == (0b110#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 5) (Sail.BitVec.extractLsb __opcode 4 0)) == (0b11111#5 : (BitVec 5))))) : Bool) : Bool), 63, (do
        let op2 := (BitVec.slice __opcode 5 3)
        let CRm := (BitVec.slice __opcode 8 4)
        (decode_autia_aarch64_instrs_integer_pac_autia_hint op2 CRm))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b1101010100000011001000#22 : (BitVec 22))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 8 6)) == (0b111#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 5) (Sail.BitVec.extractLsb __opcode 4 0)) == (0b11111#5 : (BitVec 5))))) : Bool) : Bool), 65, (do
        let op2 := (BitVec.slice __opcode 5 3)
        let CRm := (BitVec.slice __opcode 8 4)
        (decode_autib_aarch64_instrs_integer_pac_autib_hint op2 CRm))⟩,
    ⟨(((__opcode == 0b11010101000000000100000001011111#32) : Bool) : Bool), 66, (do
        let CRm := (BitVec.slice __opcode 8 4)
        if ((((((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access __opcode 8)])) != 0#1) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                       __opcode 9)])) != 0#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                     __opcode 10)])) != 0#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                   __opcode 11)])) != 0#1)) : Bool)
        then sailThrow ((Error_ConstrainedUnpredictable ()))
        else
          (do
            (decode_axflag_aarch64_instrs_integer_flags_axflag CRm)))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 31 26)) == (0b000101#6 : (BitVec 6))) : Bool) : Bool), 67, (do
        let imm26 := (BitVec.slice __opcode 0 26)
        let op := (BitVec.slice __opcode 31 1)
        (decode_b_uncond_aarch64_instrs_branch_unconditional_immediate imm26 op))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 31 26)) == (0b100101#6 : (BitVec 6))) : Bool) : Bool), 68, (do
        let imm26 := (BitVec.slice __opcode 0 26)
        let op := (BitVec.slice __opcode 31 1)
        (decode_bl_aarch64_instrs_branch_unconditional_immediate imm26 op))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x54#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (0#1 : (BitVec 1)))) : Bool) : Bool), 69, (do
        let cond := (BitVec.slice __opcode 0 4)
        let imm19 := (BitVec.slice __opcode 5 19)
        (decode_b_cond_aarch64_instrs_branch_conditional_cond cond imm19))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x54#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 4 4)) == (1#1 : (BitVec 1)))) : Bool) : Bool), 70, (do
        let cond := (BitVec.slice __opcode 0 4)
        let imm19 := (BitVec.slice __opcode 5 19)
        (decode_bc_cond_aarch64_instrs_branch_conditional_hinted cond imm19))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b1101011000111111000000#22 : (BitVec 22))) && ((Sail.BitVec.castWidth (m := 5) (Sail.BitVec.extractLsb __opcode 4 0)) == (0b00000#5 : (BitVec 5)))) : Bool) : Bool), 90, (do
        let Rm := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let M := (BitVec.slice __opcode 10 1)
        let A := (BitVec.slice __opcode 11 1)
        let op := (BitVec.slice __opcode 21 2)
        let Z := (BitVec.slice __opcode 24 1)
        (decode_blr_aarch64_instrs_branch_unconditional_register Rm Rn M A
          op Z))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 31 25)) == (0b1101011#7 : (BitVec 7))) && ((Sail.BitVec.castWidth (m := 13) (Sail.BitVec.extractLsb __opcode 23 11)) == (0b0011111100001#13 : (BitVec 13)))) : Bool) : Bool), 91, (do
        let Rm := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let M := (BitVec.slice __opcode 10 1)
        let A := (BitVec.slice __opcode 11 1)
        let op := (BitVec.slice __opcode 21 2)
        let Z := (BitVec.slice __opcode 24 1)
        (decode_blra_aarch64_instrs_branch_unconditional_register Rm
          Rn M A op Z))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b1101011000011111000000#22 : (BitVec 22))) && ((Sail.BitVec.castWidth (m := 5) (Sail.BitVec.extractLsb __opcode 4 0)) == (0b00000#5 : (BitVec 5)))) : Bool) : Bool), 92, (do
        let Rm := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let M := (BitVec.slice __opcode 10 1)
        let A := (BitVec.slice __opcode 11 1)
        let op := (BitVec.slice __opcode 21 2)
        let Z := (BitVec.slice __opcode 24 1)
        (decode_br_aarch64_instrs_branch_unconditional_register Rm
          Rn M A op Z))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 31 25)) == (0b1101011#7 : (BitVec 7))) && ((Sail.BitVec.castWidth (m := 13) (Sail.BitVec.extractLsb __opcode 23 11)) == (0b0001111100001#13 : (BitVec 13)))) : Bool) : Bool), 93, (do
        let Rm := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let M := (BitVec.slice __opcode 10 1)
        let A := (BitVec.slice __opcode 11 1)
        let op := (BitVec.slice __opcode 21 2)
        let Z := (BitVec.slice __opcode 24 1)
        (decode_bra_aarch64_instrs_branch_unconditional_register
          Rm Rn M A op Z))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b1101011001011111000000#22 : (BitVec 22))) && ((Sail.BitVec.castWidth (m := 5) (Sail.BitVec.extractLsb __opcode 4 0)) == (0b00000#5 : (BitVec 5)))) : Bool) : Bool), 94, (do
        let Rm := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let M := (BitVec.slice __opcode 10 1)
        let A := (BitVec.slice __opcode 11 1)
        let op := (BitVec.slice __opcode 21 2)
        let Z := (BitVec.slice __opcode 24 1)
        (decode_ret_aarch64_instrs_branch_unconditional_register
          Rm Rn M A op Z))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 21) (Sail.BitVec.extractLsb __opcode 31 11)) == (0b110101100101111100001#21 : (BitVec 21))) && ((Sail.BitVec.castWidth (m := 10) (Sail.BitVec.extractLsb __opcode 9 0)) == (0b1111111111#10 : (BitVec 10)))) : Bool) : Bool), 95, (do
        let Rm := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let M := (BitVec.slice __opcode 10 1)
        let A := (BitVec.slice __opcode 11 1)
        let op := (BitVec.slice __opcode 21 2)
        let Z := (BitVec.slice __opcode 24 1)
        (decode_reta_aarch64_instrs_branch_unconditional_register
          Rm Rn M A op Z))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11010100001#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 5) (Sail.BitVec.extractLsb __opcode 4 0)) == (0b00000#5 : (BitVec 5)))) : Bool) : Bool), 96, (do
        let imm16 := (BitVec.slice __opcode 5 16)
        (decode_brk_aarch64_instrs_system_exceptions_debug_breakpoint
          imm16))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 24) (Sail.BitVec.extractLsb __opcode 31 8)) == (0xD50324#24 : (BitVec 24))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 5 0)) == (0b011111#6 : (BitVec 6)))) : Bool) : Bool), 97, (do
        let op2 := (BitVec.slice __opcode 5 3)
        let CRm := (BitVec.slice __opcode 8 4)
        (decode_bti_aarch64_instrs_system_hints
          op2 CRm))⟩,
    ⟨(((__opcode == 0b11010101000000110010010100011111#32) : Bool) : Bool), 98, (do
        let op2 :=
          (BitVec.slice __opcode 5 3)
        let CRm :=
          (BitVec.slice __opcode 8 4)
        (decode_chkfeat_aarch64_instrs_system_hints
          op2 CRm))⟩,
    ⟨(((__opcode == 0b11010101000000110010001011011111#32) : Bool) : Bool), 99, (do
        let op2 :=
          (BitVec.slice __opcode 5 3)
        let CRm :=
          (BitVec.slice __opcode 8 4)
        (decode_clrbhb_aarch64_instrs_system_hints
          op2 CRm))⟩,
    ⟨(((__opcode == 0b11010101000000110010001010011111#32) : Bool) : Bool), 100, (do
        let op2 :=
          (BitVec.slice __opcode 5
            3)
        let CRm :=
          (BitVec.slice __opcode 8
            4)
        (decode_csdb_aarch64_instrs_system_hints
          op2 CRm))⟩,
    ⟨(((__opcode == 0b11010101000000110010000011011111#32) : Bool) : Bool), 101, (do
        let op2 :=
          (BitVec.slice
            __opcode 5 3)
        let CRm :=
          (BitVec.slice
            __opcode 8 4)
        (decode_dgh_aarch64_instrs_system_hints
          op2 CRm))⟩,
    ⟨(((__opcode == 0b11010101000000110010001000011111#32) : Bool) : Bool), 102, (do
        let op2 :=
          (BitVec.slice
            __opcode 5 3)
        let CRm :=
          (BitVec.slice
            __opcode 8 4)
        (decode_esb_aarch64_instrs_system_hints
          op2 CRm))⟩,
    ⟨(((__opcode == 0b11010101000000110010001001111111#32) : Bool) : Bool), 103, (do
        let op2 :=
          (BitVec.slice
            __opcode 5
            3)
        let CRm :=
          (BitVec.slice
            __opcode 8
            4)
        (decode_gcsb_aarch64_instrs_system_hints
          op2 CRm))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 20) (Sail.BitVec.extractLsb __opcode 31 12)) == (0xD5032#20 : (BitVec 20))) && ((Sail.BitVec.castWidth (m := 5) (Sail.BitVec.extractLsb __opcode 4 0)) == (0b11111#5 : (BitVec 5)))) : Bool) : Bool), 104, (do
        let op2 :=
          (BitVec.slice
            __opcode
            5 3)
        let CRm :=
          (BitVec.slice
            __opcode
            8 4)
        (decode_hint_aarch64_instrs_system_hints
          op2 CRm))⟩,
    ⟨(((__opcode == 0b11010101000000110010000000011111#32) : Bool) : Bool), 105, (do
        let op2 :=
          (BitVec.slice
            __opcode
            5
            3)
        let CRm :=
          (BitVec.slice
            __opcode
            8
            4)
        (decode_nop_aarch64_instrs_system_hints
          op2
          CRm))⟩,
    ⟨(((__opcode == 0b11010101000000110010001000111111#32) : Bool) : Bool), 106, (do
        let op2 :=
          (BitVec.slice
            __opcode
            5
            3)
        let CRm :=
          (BitVec.slice
            __opcode
            8
            4)
        (decode_psb_aarch64_instrs_system_hints
          op2
          CRm))⟩,
    ⟨(((__opcode == 0b11010101000000110010000010011111#32) : Bool) : Bool), 107, (do
        let op2 :=
          (BitVec.slice
            __opcode
            5
            3)
        let CRm :=
          (BitVec.slice
            __opcode
            8
            4)
        (decode_sev_aarch64_instrs_system_hints
          op2
          CRm))⟩,
    ⟨(((__opcode == 0b11010101000000110010000010111111#32) : Bool) : Bool), 108, (do
        let op2 :=
          (BitVec.slice
            __opcode
            5
            3)
        let CRm :=
          (BitVec.slice
            __opcode
            8
            4)
        (decode_sevl_aarch64_instrs_system_hints
          op2
          CRm))⟩,
    ⟨(((__opcode == 0b11010101000000110010001001011111#32) : Bool) : Bool), 109, (do
        let op2 :=
          (BitVec.slice
            __opcode
            5
            3)
        let CRm :=
          (BitVec.slice
            __opcode
            8
            4)
        (decode_tsb_aarch64_instrs_system_hints
          op2
          CRm))⟩,
    ⟨(((__opcode == 0b11010101000000110010000001011111#32) : Bool) : Bool), 110, (do
        let op2 :=
          (BitVec.slice
            __opcode
            5
            3)
        let CRm :=
          (BitVec.slice
            __opcode
            8
            4)
        (decode_wfe_aarch64_instrs_system_hints
          op2
          CRm))⟩,
    ⟨(((__opcode == 0b11010101000000110010000001111111#32) : Bool) : Bool), 111, (do
        let op2 :=
          (BitVec.slice
            __opcode
            5
            3)
        let CRm :=
          (BitVec.slice
            __opcode
            8
            4)
        (decode_wfi_aarch64_instrs_system_hints
          op2
          CRm))⟩,
    ⟨(((__opcode == 0b11010101000000110010000000111111#32) : Bool) : Bool), 112, (do
        let op2 :=
          (BitVec.slice
            __opcode
            5
            3)
        let CRm :=
          (BitVec.slice
            __opcode
            8
            4)
        (decode_yield_aarch64_instrs_system_hints
          op2
          CRm))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 30 24)) == (0b0110101#7 : (BitVec 7))) : Bool) : Bool), 117, (do
        let Rt :=
          (BitVec.slice
            __opcode
            0
            5)
        let imm19 :=
          (BitVec.slice
            __opcode
            5
            19)
        let op :=
          (BitVec.slice
            __opcode
            24
            1)
        let sf :=
          (BitVec.slice
            __opcode
            31
            1)
        (decode_cbnz_aarch64_instrs_branch_conditional_compare
          Rt
          imm19
          op
          sf))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 30 24)) == (0b0110100#7 : (BitVec 7))) : Bool) : Bool), 118, (do
        let Rt :=
          (BitVec.slice
            __opcode
            0
            5)
        let imm19 :=
          (BitVec.slice
            __opcode
            5
            19)
        let op :=
          (BitVec.slice
            __opcode
            24
            1)
        let sf :=
          (BitVec.slice
            __opcode
            31
            1)
        (decode_cbz_aarch64_instrs_branch_conditional_compare
          Rt
          imm19
          op
          sf))⟩,
    ⟨(((__opcode == 0b11010101000000000100000000011111#32) : Bool) : Bool), 123, (do
        let CRm :=
          (BitVec.slice
            __opcode
            8
            4)
        if ((((((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                       __opcode
                       8)])) != 0#1) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                       __opcode
                       9)])) != 0#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                     __opcode
                     10)])) != 0#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                   __opcode
                   11)])) != 0#1)) : Bool)
        then
          sailThrow ((Error_ConstrainedUnpredictable
            ()))
        else
          (do
            (decode_cfinv_aarch64_instrs_integer_flags_cfinv
              CRm)))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 20) (Sail.BitVec.extractLsb __opcode 31 12)) == (0xD5033#20 : (BitVec 20))) && ((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 7 0)) == (0x5F#8 : (BitVec 8)))) : Bool) : Bool), 124, (do
        let CRm :=
          (BitVec.slice
            __opcode
            8
            4)
        (decode_clrex_aarch64_instrs_system_monitors
          CRm))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11010100101#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 5) (Sail.BitVec.extractLsb __opcode 4 0)) == (0b00001#5 : (BitVec 5)))) : Bool) : Bool), 192, (do
        let LL :=
          (BitVec.slice
            __opcode
            0
            2)
        let imm16 :=
          (BitVec.slice
            __opcode
            5
            16)
        (decode_dcps1_aarch64_instrs_system_exceptions_debug_exception
          LL
          imm16))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11010100101#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 5) (Sail.BitVec.extractLsb __opcode 4 0)) == (0b00010#5 : (BitVec 5)))) : Bool) : Bool), 193, (do
        let LL :=
          (BitVec.slice
            __opcode
            0
            2)
        let imm16 :=
          (BitVec.slice
            __opcode
            5
            16)
        (decode_dcps2_aarch64_instrs_system_exceptions_debug_exception
          LL
          imm16))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11010100101#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 5) (Sail.BitVec.extractLsb __opcode 4 0)) == (0b00011#5 : (BitVec 5)))) : Bool) : Bool), 194, (do
        let LL :=
          (BitVec.slice
            __opcode
            0
            2)
        let imm16 :=
          (BitVec.slice
            __opcode
            5
            16)
        (decode_dcps3_aarch64_instrs_system_exceptions_debug_exception
          LL
          imm16))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 20) (Sail.BitVec.extractLsb __opcode 31 12)) == (0xD5033#20 : (BitVec 20))) && ((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 7 0)) == (0xBF#8 : (BitVec 8)))) : Bool) : Bool), 195, (do
        let opc :=
          (BitVec.slice
            __opcode
            5
            2)
        let CRm :=
          (BitVec.slice
            __opcode
            8
            4)
        (decode_dmb_aarch64_instrs_system_barriers_dmb
          opc
          CRm))⟩,
    ⟨(((__opcode == 0b11010110101111110000001111100000#32) : Bool) : Bool), 196, (do
        (decode_drps_aarch64_instrs_branch_unconditional_dret
          ()))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 20) (Sail.BitVec.extractLsb __opcode 31 12)) == (0xD5033#20 : (BitVec 20))) && ((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 7 0)) == (0x9F#8 : (BitVec 8)))) : Bool) : Bool), 197, (do
        let opc :=
          (BitVec.slice
            __opcode
            5
            2)
        let CRm :=
          (BitVec.slice
            __opcode
            8
            4)
        (decode_dsb_aarch64_instrs_system_barriers_dsb
          opc
          CRm))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 20) (Sail.BitVec.extractLsb __opcode 31 12)) == (0xD5033#20 : (BitVec 20))) && ((Sail.BitVec.castWidth (m := 10) (Sail.BitVec.extractLsb __opcode 9 0)) == (0b1000111111#10 : (BitVec 10)))) : Bool) : Bool), 198, (do
        let imm2 :=
          (BitVec.slice
            __opcode
            10
            2)
        (decode_dsb_aarch64_instrs_system_barriers_dsb_nxs
          imm2))⟩,
    ⟨(((__opcode == 0b11010110100111110000001111100000#32) : Bool) : Bool), 203, (do
        let op4 :=
          (BitVec.slice
            __opcode
            0
            5)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let M :=
          (BitVec.slice
            __opcode
            10
            1)
        let A :=
          (BitVec.slice
            __opcode
            11
            1)
        (decode_eret_aarch64_instrs_branch_unconditional_eret
          op4
          Rn
          M
          A))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 21) (Sail.BitVec.extractLsb __opcode 31 11)) == (0b110101101001111100001#21 : (BitVec 21))) && ((Sail.BitVec.castWidth (m := 10) (Sail.BitVec.extractLsb __opcode 9 0)) == (0b1111111111#10 : (BitVec 10)))) : Bool) : Bool), 204, (do
        let op4 :=
          (BitVec.slice
            __opcode
            0
            5)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let M :=
          (BitVec.slice
            __opcode
            10
            1)
        let A :=
          (BitVec.slice
            __opcode
            11
            1)
        (decode_ereta_aarch64_instrs_branch_unconditional_eret
          op4
          Rn
          M
          A))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11010100010#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 5) (Sail.BitVec.extractLsb __opcode 4 0)) == (0b00000#5 : (BitVec 5)))) : Bool) : Bool), 478, (do
        let imm16 :=
          (BitVec.slice
            __opcode
            5
            16)
        (decode_hlt_aarch64_instrs_system_exceptions_debug_halt
          imm16))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11010100000#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 5) (Sail.BitVec.extractLsb __opcode 4 0)) == (0b00010#5 : (BitVec 5)))) : Bool) : Bool), 479, (do
        let imm16 :=
          (BitVec.slice
            __opcode
            5
            16)
        (decode_hvc_aarch64_instrs_system_exceptions_runtime_hvc
          imm16))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 20) (Sail.BitVec.extractLsb __opcode 31 12)) == (0xD5033#20 : (BitVec 20))) && ((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 7 0)) == (0xDF#8 : (BitVec 8)))) : Bool) : Bool), 483, (do
        let opc :=
          (BitVec.slice
            __opcode
            5
            2)
        let CRm :=
          (BitVec.slice
            __opcode
            8
            4)
        (decode_isb_aarch64_instrs_system_barriers_isb
          opc
          CRm))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xD57#12 : (BitVec 12))) : Bool) : Bool), 699, (do
        let Rt :=
          (BitVec.slice
            __opcode
            0
            5)
        let op2 :=
          (BitVec.slice
            __opcode
            5
            3)
        let CRm :=
          (BitVec.slice
            __opcode
            8
            4)
        let CRn :=
          (BitVec.slice
            __opcode
            12
            4)
        let op1 :=
          (BitVec.slice
            __opcode
            16
            3)
        let o0 :=
          (BitVec.slice
            __opcode
            19
            1)
        let L :=
          (BitVec.slice
            __opcode
            21
            1)
        (decode_mrrs_aarch64_instrs_system_register_system_128
          Rt
          op2
          CRm
          CRn
          op1
          o0
          L))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xD55#12 : (BitVec 12))) : Bool) : Bool), 700, (do
        let Rt :=
          (BitVec.slice
            __opcode
            0
            5)
        let op2 :=
          (BitVec.slice
            __opcode
            5
            3)
        let CRm :=
          (BitVec.slice
            __opcode
            8
            4)
        let CRn :=
          (BitVec.slice
            __opcode
            12
            4)
        let op1 :=
          (BitVec.slice
            __opcode
            16
            3)
        let o0 :=
          (BitVec.slice
            __opcode
            19
            1)
        let L :=
          (BitVec.slice
            __opcode
            21
            1)
        (decode_msrr_aarch64_instrs_system_register_system_128
          Rt
          op2
          CRm
          CRn
          op1
          o0
          L))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xD53#12 : (BitVec 12))) : Bool) : Bool), 701, (do
        let Rt :=
          (BitVec.slice
            __opcode
            0
            5)
        let op2 :=
          (BitVec.slice
            __opcode
            5
            3)
        let CRm :=
          (BitVec.slice
            __opcode
            8
            4)
        let CRn :=
          (BitVec.slice
            __opcode
            12
            4)
        let op1 :=
          (BitVec.slice
            __opcode
            16
            3)
        let o0 :=
          (BitVec.slice
            __opcode
            19
            1)
        let L :=
          (BitVec.slice
            __opcode
            21
            1)
        (decode_mrs_aarch64_instrs_system_register_system
          Rt
          op2
          CRm
          CRn
          op1
          o0
          L))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xD51#12 : (BitVec 12))) : Bool) : Bool), 702, (do
        let Rt :=
          (BitVec.slice
            __opcode
            0
            5)
        let op2 :=
          (BitVec.slice
            __opcode
            5
            3)
        let CRm :=
          (BitVec.slice
            __opcode
            8
            4)
        let CRn :=
          (BitVec.slice
            __opcode
            12
            4)
        let op1 :=
          (BitVec.slice
            __opcode
            16
            3)
        let o0 :=
          (BitVec.slice
            __opcode
            19
            1)
        let L :=
          (BitVec.slice
            __opcode
            21
            1)
        (decode_msr_reg_aarch64_instrs_system_register_system
          Rt
          op2
          CRm
          CRn
          op1
          o0
          L))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 13) (Sail.BitVec.extractLsb __opcode 31 19)) == (0b1101010100000#13 : (BitVec 13))) && (((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb __opcode 15 12)) == (0x4#4 : (BitVec 4))) && ((Sail.BitVec.castWidth (m := 5) (Sail.BitVec.extractLsb __opcode 4 0)) == (0b11111#5 : (BitVec 5))))) : Bool) : Bool), 703, (do
        let op2 :=
          (BitVec.slice
            __opcode
            5
            3)
        let CRm :=
          (BitVec.slice
            __opcode
            8
            4)
        let op1 :=
          (BitVec.slice
            __opcode
            16
            3)
        (decode_msr_imm_aarch64_instrs_system_register_cpsr
          op2
          CRm
          op1))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b1101010100000011001000#22 : (BitVec 22))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 8 6)) == (0b100#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 5) (Sail.BitVec.extractLsb __opcode 4 0)) == (0b11111#5 : (BitVec 5))))) : Bool) : Bool), 712, (do
        let op2 :=
          (BitVec.slice
            __opcode
            5
            3)
        let CRm :=
          (BitVec.slice
            __opcode
            8
            4)
        (decode_pacia_aarch64_instrs_integer_pac_pacia_hint
          op2
          CRm))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b1101010100000011001000#22 : (BitVec 22))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 8 6)) == (0b101#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 5) (Sail.BitVec.extractLsb __opcode 4 0)) == (0b11111#5 : (BitVec 5))))) : Bool) : Bool), 714, (do
        let op2 :=
          (BitVec.slice
            __opcode
            5
            3)
        let CRm :=
          (BitVec.slice
            __opcode
            8
            4)
        (decode_pacib_aarch64_instrs_integer_pac_pacib_hint
          op2
          CRm))⟩,
    ⟨(((__opcode == 0b11010101000000110011000011111111#32) : Bool) : Bool), 768, (do
        let opc :=
          (BitVec.slice
            __opcode
            5
            2)
        let CRm :=
          (BitVec.slice
            __opcode
            8
            4)
        if ((((((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                       __opcode
                       8)])) != 0#1) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                       __opcode
                       9)])) != 0#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                     __opcode
                     10)])) != 0#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                   __opcode
                   11)])) != 0#1)) : Bool)
        then
          sailThrow ((Error_ConstrainedUnpredictable
            ()))
        else
          (do
            (decode_sb_aarch64_instrs_system_barriers_sb
              opc
              CRm)))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11010100000#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 5) (Sail.BitVec.extractLsb __opcode 4 0)) == (0b00011#5 : (BitVec 5)))) : Bool) : Bool), 846, (do
        let imm16 :=
          (BitVec.slice
            __opcode
            5
            16)
        (decode_smc_aarch64_instrs_system_exceptions_runtime_smc
          imm16))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11010100000#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 5) (Sail.BitVec.extractLsb __opcode 4 0)) == (0b00001#5 : (BitVec 5)))) : Bool) : Bool), 999, (do
        let imm16 :=
          (BitVec.slice
            __opcode
            5
            16)
        (decode_svc_aarch64_instrs_system_exceptions_runtime_svc
          imm16))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 13) (Sail.BitVec.extractLsb __opcode 31 19)) == (0b1101010100001#13 : (BitVec 13))) : Bool) : Bool), 1004, (do
        let Rt :=
          (BitVec.slice
            __opcode
            0
            5)
        let op2 :=
          (BitVec.slice
            __opcode
            5
            3)
        let CRm :=
          (BitVec.slice
            __opcode
            8
            4)
        let CRn :=
          (BitVec.slice
            __opcode
            12
            4)
        let op1 :=
          (BitVec.slice
            __opcode
            16
            3)
        let L :=
          (BitVec.slice
            __opcode
            21
            1)
        (decode_sys_aarch64_instrs_system_sysops
          Rt
          op2
          CRm
          CRn
          op1
          L))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 13) (Sail.BitVec.extractLsb __opcode 31 19)) == (0b1101010100101#13 : (BitVec 13))) : Bool) : Bool), 1005, (do
        let Rt :=
          (BitVec.slice
            __opcode
            0
            5)
        let op2 :=
          (BitVec.slice
            __opcode
            5
            3)
        let CRm :=
          (BitVec.slice
            __opcode
            8
            4)
        let CRn :=
          (BitVec.slice
            __opcode
            12
            4)
        let op1 :=
          (BitVec.slice
            __opcode
            16
            3)
        let L :=
          (BitVec.slice
            __opcode
            21
            1)
        (decode_sysl_aarch64_instrs_system_sysops
          Rt
          op2
          CRm
          CRn
          op1
          L))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 13) (Sail.BitVec.extractLsb __opcode 31 19)) == (0b1101010101001#13 : (BitVec 13))) : Bool) : Bool), 1006, (do
        let Rt :=
          (BitVec.slice
            __opcode
            0
            5)
        let op2 :=
          (BitVec.slice
            __opcode
            5
            3)
        let CRm :=
          (BitVec.slice
            __opcode
            8
            4)
        let CRn :=
          (BitVec.slice
            __opcode
            12
            4)
        let op1 :=
          (BitVec.slice
            __opcode
            16
            3)
        let L :=
          (BitVec.slice
            __opcode
            21
            1)
        (decode_sysp_aarch64_instrs_system_sysops_128
          Rt
          op2
          CRm
          CRn
          op1
          L))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 30 24)) == (0b0110111#7 : (BitVec 7))) : Bool) : Bool), 1009, (do
        let Rt :=
          (BitVec.slice
            __opcode
            0
            5)
        let imm14 :=
          (BitVec.slice
            __opcode
            5
            14)
        let b40 :=
          (BitVec.slice
            __opcode
            19
            5)
        let op :=
          (BitVec.slice
            __opcode
            24
            1)
        let b5 :=
          (BitVec.slice
            __opcode
            31
            1)
        (decode_tbnz_aarch64_instrs_branch_conditional_test
          Rt
          imm14
          b40
          op
          b5))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 7) (Sail.BitVec.extractLsb __opcode 30 24)) == (0b0110110#7 : (BitVec 7))) : Bool) : Bool), 1010, (do
        let Rt :=
          (BitVec.slice
            __opcode
            0
            5)
        let imm14 :=
          (BitVec.slice
            __opcode
            5
            14)
        let b40 :=
          (BitVec.slice
            __opcode
            19
            5)
        let op :=
          (BitVec.slice
            __opcode
            24
            1)
        let b5 :=
          (BitVec.slice
            __opcode
            31
            1)
        (decode_tbz_aarch64_instrs_branch_conditional_test
          Rt
          imm14
          b40
          op
          b5))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11010100011#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 5) (Sail.BitVec.extractLsb __opcode 4 0)) == (0b00000#5 : (BitVec 5)))) : Bool) : Bool), 1011, (do
        let imm16 :=
          (BitVec.slice
            __opcode
            5
            16)
        (decode_tcancel_aarch64_instrs_system_tme_tcancel
          imm16))⟩,
    ⟨(((__opcode == 0b11010101000000110011000001111111#32) : Bool) : Bool), 1012, (do
        (decode_tcommit_aarch64_instrs_system_tme_tcommit
          ()))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 27) (Sail.BitVec.extractLsb __opcode 31 5)) == (0b110101010010001100110000011#27 : (BitVec 27))) : Bool) : Bool), 1015, (do
        let Rt :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_tstart_aarch64_instrs_system_tme_tstart
          Rt))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 27) (Sail.BitVec.extractLsb __opcode 31 5)) == (0b110101010010001100110001011#27 : (BitVec 27))) : Bool) : Bool), 1016, (do
        let Rt :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_ttest_aarch64_instrs_system_tme_ttest
          Rt))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 27) (Sail.BitVec.extractLsb __opcode 31 5)) == (0b110101010000001100010000000#27 : (BitVec 27))) : Bool) : Bool), 1028, (do
        let Rd :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_wfet_aarch64_instrs_system_sysinstwithreg_wfet
          Rd))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 27) (Sail.BitVec.extractLsb __opcode 31 5)) == (0b110101010000001100010000001#27 : (BitVec 27))) : Bool) : Bool), 1029, (do
        let Rd :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_wfit_aarch64_instrs_system_sysinstwithreg_wfit
          Rd))⟩,
    ⟨(((__opcode == 0b11010101000000000100000000111111#32) : Bool) : Bool), 1030, (do
        let CRm :=
          (BitVec.slice
            __opcode
            8
            4)
        if ((((((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                       __opcode
                       8)])) != 0#1) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                       __opcode
                       9)])) != 0#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                     __opcode
                     10)])) != 0#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                   __opcode
                   11)])) != 0#1)) : Bool)
        then
          sailThrow ((Error_ConstrainedUnpredictable
            ()))
        else
          (do
            (decode_xaflag_aarch64_instrs_integer_flags_xaflag
              CRm)))⟩,
    ⟨(((__opcode == 0b11010101000000110010000011111111#32) : Bool) : Bool), 1033, (do
        (decode_xpac_aarch64_instrs_integer_pac_strip_hint
          ()))⟩ ]

end
end IsaWitness.Std.Cycle.RegistryV2.Model
