/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Site
public import ArmFull.Fn.M0955

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.exception

def immSites (__opcode : BitVec 32) : List (Site Unit) := [
    ⟨((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 30 23)) == (0x22#8 : (BitVec 8))) : Bool) : Bool), 18, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let imm12 := (BitVec.slice __opcode 10 12)
        let sh := (BitVec.slice __opcode 22 1)
        let S := (BitVec.slice __opcode 29 1)
        let op := (BitVec.slice __opcode 30 1)
        let sf := (BitVec.slice __opcode 31 1)
        (decode_add_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate Rd Rn imm12 sh S op
          sf))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 30 23)) == (0x62#8 : (BitVec 8))) : Bool) : Bool), 19, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let imm12 := (BitVec.slice __opcode 10 12)
        let sh := (BitVec.slice __opcode 22 1)
        let S := (BitVec.slice __opcode 29 1)
        let op := (BitVec.slice __opcode 30 1)
        let sf := (BitVec.slice __opcode 31 1)
        (decode_adds_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate Rd Rn imm12 sh
          S op sf))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 30 23)) == (0xA2#8 : (BitVec 8))) : Bool) : Bool), 20, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let imm12 := (BitVec.slice __opcode 10 12)
        let sh := (BitVec.slice __opcode 22 1)
        let S := (BitVec.slice __opcode 29 1)
        let op := (BitVec.slice __opcode 30 1)
        let sf := (BitVec.slice __opcode 31 1)
        (decode_sub_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate Rd Rn imm12
          sh S op sf))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 30 23)) == (0xE2#8 : (BitVec 8))) : Bool) : Bool), 21, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let imm12 := (BitVec.slice __opcode 10 12)
        let sh := (BitVec.slice __opcode 22 1)
        let S := (BitVec.slice __opcode 29 1)
        let op := (BitVec.slice __opcode 30 1)
        let sf := (BitVec.slice __opcode 31 1)
        (decode_subs_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate Rd Rn
          imm12 sh S op sf))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 10) (Sail.BitVec.extractLsb __opcode 31 22)) == (0b1001000110#10 : (BitVec 10))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 15 14)) == (0b00#2 : (BitVec 2)))) : Bool) : Bool), 26, (do
        let Xd := (BitVec.slice __opcode 0 5)
        let Xn := (BitVec.slice __opcode 5 5)
        let uimm4 := (BitVec.slice __opcode 10 4)
        let op3 := (BitVec.slice __opcode 14 2)
        let uimm6 := (BitVec.slice __opcode 16 6)
        if ((((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access __opcode 14)])) != 0#1) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                   __opcode 15)])) != 0#1)) : Bool)
        then sailThrow ((Error_ConstrainedUnpredictable ()))
        else
          (do
            (decode_addg_aarch64_instrs_integer_tags_mcaddtag Xd Xn uimm4 op3 uimm6)))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 5) (Sail.BitVec.extractLsb __opcode 28 24)) == (0b10000#5 : (BitVec 5)))) : Bool) : Bool), 34, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let immhi := (BitVec.slice __opcode 5 19)
        let immlo := (BitVec.slice __opcode 29 2)
        let op := (BitVec.slice __opcode 31 1)
        (decode_adr_aarch64_instrs_integer_arithmetic_address_pc_rel Rd immhi
          immlo op))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 5) (Sail.BitVec.extractLsb __opcode 28 24)) == (0b10000#5 : (BitVec 5)))) : Bool) : Bool), 35, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let immhi := (BitVec.slice __opcode 5 19)
        let immlo := (BitVec.slice __opcode 29 2)
        let op := (BitVec.slice __opcode 31 1)
        (decode_adrp_aarch64_instrs_integer_arithmetic_address_pc_rel Rd immhi
          immlo op))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 30 23)) == (0x24#8 : (BitVec 8))) : Bool) : Bool), 40, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let imms := (BitVec.slice __opcode 10 6)
        let immr := (BitVec.slice __opcode 16 6)
        let N := (BitVec.slice __opcode 22 1)
        let opc := (BitVec.slice __opcode 29 2)
        let sf := (BitVec.slice __opcode 31 1)
        (decode_and_log_imm_aarch64_instrs_integer_logical_immediate Rd Rn
          imms immr N opc sf))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 30 23)) == (0xE4#8 : (BitVec 8))) : Bool) : Bool), 41, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let imms := (BitVec.slice __opcode 10 6)
        let immr := (BitVec.slice __opcode 16 6)
        let N := (BitVec.slice __opcode 22 1)
        let opc := (BitVec.slice __opcode 29 2)
        let sf := (BitVec.slice __opcode 31 1)
        (decode_ands_log_imm_aarch64_instrs_integer_logical_immediate
          Rd Rn imms immr N opc sf))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 30 23)) == (0xA4#8 : (BitVec 8))) : Bool) : Bool), 42, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let imms := (BitVec.slice __opcode 10 6)
        let immr := (BitVec.slice __opcode 16 6)
        let N := (BitVec.slice __opcode 22 1)
        let opc := (BitVec.slice __opcode 29 2)
        let sf := (BitVec.slice __opcode 31 1)
        (decode_eor_log_imm_aarch64_instrs_integer_logical_immediate
          Rd Rn imms immr N opc sf))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 30 23)) == (0x64#8 : (BitVec 8))) : Bool) : Bool), 43, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let imms := (BitVec.slice __opcode 10 6)
        let immr := (BitVec.slice __opcode 16 6)
        let N := (BitVec.slice __opcode 22 1)
        let opc := (BitVec.slice __opcode 29 2)
        let sf := (BitVec.slice __opcode 31 1)
        (decode_orr_log_imm_aarch64_instrs_integer_logical_immediate
          Rd Rn imms immr N opc sf))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 30 23)) == (0x66#8 : (BitVec 8))) : Bool) : Bool), 76, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let imms := (BitVec.slice __opcode 10 6)
        let immr := (BitVec.slice __opcode 16 6)
        let N := (BitVec.slice __opcode 22 1)
        let opc := (BitVec.slice __opcode 29 2)
        let sf := (BitVec.slice __opcode 31 1)
        (decode_bfm_aarch64_instrs_integer_bitfield Rd Rn
          imms immr N opc sf))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 30 23)) == (0x26#8 : (BitVec 8))) : Bool) : Bool), 77, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let imms := (BitVec.slice __opcode 10 6)
        let immr := (BitVec.slice __opcode 16 6)
        let N := (BitVec.slice __opcode 22 1)
        let opc := (BitVec.slice __opcode 29 2)
        let sf := (BitVec.slice __opcode 31 1)
        (decode_sbfm_aarch64_instrs_integer_bitfield
          Rd Rn imms immr N opc sf))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 30 23)) == (0xA6#8 : (BitVec 8))) : Bool) : Bool), 78, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let imms := (BitVec.slice __opcode 10 6)
        let immr := (BitVec.slice __opcode 16 6)
        let N := (BitVec.slice __opcode 22 1)
        let opc := (BitVec.slice __opcode 29 2)
        let sf := (BitVec.slice __opcode 31 1)
        (decode_ubfm_aarch64_instrs_integer_bitfield
          Rd Rn imms immr N opc sf))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 30 23)) == (0x27#8 : (BitVec 8))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (0#1 : (BitVec 1)))) : Bool) : Bool), 206, (do
        let Rd := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let imms :=
          (BitVec.slice __opcode 10 6)
        let Rm := (BitVec.slice __opcode 16 5)
        let N := (BitVec.slice __opcode 22 1)
        let sf := (BitVec.slice __opcode 31 1)
        (decode_extr_aarch64_instrs_integer_ins_ext_extract_immediate
          Rd Rn imms Rm N sf))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 30 23)) == (0xE5#8 : (BitVec 8))) : Bool) : Bool), 696, (do
        let Rd :=
          (BitVec.slice __opcode 0 5)
        let imm16 :=
          (BitVec.slice __opcode 5 16)
        let hw :=
          (BitVec.slice __opcode 21 2)
        let opc :=
          (BitVec.slice __opcode 29 2)
        let sf :=
          (BitVec.slice __opcode 31 1)
        (decode_movk_aarch64_instrs_integer_ins_ext_insert_movewide
          Rd imm16 hw opc sf))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 30 23)) == (0x25#8 : (BitVec 8))) : Bool) : Bool), 697, (do
        let Rd :=
          (BitVec.slice __opcode 0 5)
        let imm16 :=
          (BitVec.slice __opcode 5 16)
        let hw :=
          (BitVec.slice __opcode 21 2)
        let opc :=
          (BitVec.slice __opcode 29 2)
        let sf :=
          (BitVec.slice __opcode 31 1)
        (decode_movn_aarch64_instrs_integer_ins_ext_insert_movewide
          Rd imm16 hw opc sf))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 30 23)) == (0xA5#8 : (BitVec 8))) : Bool) : Bool), 698, (do
        let Rd :=
          (BitVec.slice __opcode 0
            5)
        let imm16 :=
          (BitVec.slice __opcode 5
            16)
        let hw :=
          (BitVec.slice __opcode
            21 2)
        let opc :=
          (BitVec.slice __opcode
            29 2)
        let sf :=
          (BitVec.slice __opcode
            31 1)
        (decode_movz_aarch64_instrs_integer_ins_ext_insert_movewide
          Rd imm16 hw opc sf))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 13) (Sail.BitVec.extractLsb __opcode 30 18)) == (0b0010001110000#13 : (BitVec 13))) : Bool) : Bool), 832, (do
        let Rd :=
          (BitVec.slice
            __opcode 0 5)
        let Rn :=
          (BitVec.slice
            __opcode 5 5)
        let imm8 :=
          (BitVec.slice
            __opcode 10 8)
        let sf :=
          (BitVec.slice
            __opcode 31 1)
        (decode_smax_imm_aarch64_instrs_integer_arithmetic_max_min_smax_imm
          Rd Rn imm8 sf))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 13) (Sail.BitVec.extractLsb __opcode 30 18)) == (0b0010001110010#13 : (BitVec 13))) : Bool) : Bool), 847, (do
        let Rd :=
          (BitVec.slice
            __opcode 0 5)
        let Rn :=
          (BitVec.slice
            __opcode 5 5)
        let imm8 :=
          (BitVec.slice
            __opcode 10 8)
        let sf :=
          (BitVec.slice
            __opcode 31 1)
        (decode_smin_imm_aarch64_instrs_integer_arithmetic_max_min_smin_imm
          Rd Rn imm8 sf))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 10) (Sail.BitVec.extractLsb __opcode 31 22)) == (0b1101000110#10 : (BitVec 10))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 15 14)) == (0b00#2 : (BitVec 2)))) : Bool) : Bool), 990, (do
        let Xd :=
          (BitVec.slice
            __opcode 0
            5)
        let Xn :=
          (BitVec.slice
            __opcode 5
            5)
        let uimm4 :=
          (BitVec.slice
            __opcode
            10 4)
        let op3 :=
          (BitVec.slice
            __opcode
            14 2)
        let uimm6 :=
          (BitVec.slice
            __opcode
            16 6)
        if ((((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                   __opcode
                   14)])) != 0#1) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                   __opcode
                   15)])) != 0#1)) : Bool)
        then
          sailThrow ((Error_ConstrainedUnpredictable
            ()))
        else
          (do
            (decode_subg_aarch64_instrs_integer_tags_mcsubtag
              Xd Xn
              uimm4
              op3
              uimm6)))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 13) (Sail.BitVec.extractLsb __opcode 30 18)) == (0b0010001110001#13 : (BitVec 13))) : Bool) : Bool), 1018, (do
        let Rd :=
          (BitVec.slice
            __opcode
            0 5)
        let Rn :=
          (BitVec.slice
            __opcode
            5 5)
        let imm8 :=
          (BitVec.slice
            __opcode
            10 8)
        let sf :=
          (BitVec.slice
            __opcode
            31 1)
        (decode_umax_imm_aarch64_instrs_integer_arithmetic_max_min_umax_imm
          Rd Rn
          imm8 sf))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 13) (Sail.BitVec.extractLsb __opcode 30 18)) == (0b0010001110011#13 : (BitVec 13))) : Bool) : Bool), 1021, (do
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
        let imm8 :=
          (BitVec.slice
            __opcode
            10
            8)
        let sf :=
          (BitVec.slice
            __opcode
            31
            1)
        (decode_umin_imm_aarch64_instrs_integer_arithmetic_max_min_umin_imm
          Rd
          Rn
          imm8
          sf))⟩ ]

end
end IsaWitness.Std.Cycle.RegistryV2.Model
