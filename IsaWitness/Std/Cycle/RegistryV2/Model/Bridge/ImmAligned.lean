/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.Certify
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.ImmLaw
import all IsaWitness.Std.Base.Inventory.Defs

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
public section
universe u

open Sail IsaWitness.Std.Decode.SimdRouting IsaWitness.Std.Cycle
namespace Bridge

theorem aligned_18 : Aligned .«add_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate» :=
  certify imm_law _ (by rfl) (by rfl)

theorem aligned_19 : Aligned .«adds_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate» :=
  certify imm_law _ (by rfl) (by rfl)

theorem aligned_20 : Aligned .«sub_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate» :=
  certify imm_law _ (by rfl) (by rfl)

theorem aligned_21 : Aligned .«subs_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate» :=
  certify imm_law _ (by rfl) (by rfl)

theorem aligned_34 : Aligned .«adr_aarch64_instrs_integer_arithmetic_address_pc_rel» :=
  certify imm_law _ (by rfl) (by rfl)

theorem aligned_35 : Aligned .«adrp_aarch64_instrs_integer_arithmetic_address_pc_rel» :=
  certify imm_law _ (by rfl) (by rfl)

theorem aligned_40 : Aligned .«and_log_imm_aarch64_instrs_integer_logical_immediate» :=
  certify imm_law _ (by rfl) (by rfl)

theorem aligned_41 : Aligned .«ands_log_imm_aarch64_instrs_integer_logical_immediate» :=
  certify imm_law _ (by rfl) (by rfl)

theorem aligned_42 : Aligned .«eor_log_imm_aarch64_instrs_integer_logical_immediate» :=
  certify imm_law _ (by rfl) (by rfl)

theorem aligned_43 : Aligned .«orr_log_imm_aarch64_instrs_integer_logical_immediate» :=
  certify imm_law _ (by rfl) (by rfl)

theorem aligned_76 : Aligned .«bfm_aarch64_instrs_integer_bitfield» :=
  certify imm_law _ (by rfl) (by rfl)

theorem aligned_77 : Aligned .«sbfm_aarch64_instrs_integer_bitfield» :=
  certify imm_law _ (by rfl) (by rfl)

theorem aligned_78 : Aligned .«ubfm_aarch64_instrs_integer_bitfield» :=
  certify imm_law _ (by rfl) (by rfl)

theorem aligned_206 : Aligned .«extr_aarch64_instrs_integer_ins_ext_extract_immediate» :=
  certify imm_law _ (by rfl) (by rfl)

theorem aligned_696 : Aligned .«movk_aarch64_instrs_integer_ins_ext_insert_movewide» :=
  certify imm_law _ (by rfl) (by rfl)

theorem aligned_697 : Aligned .«movn_aarch64_instrs_integer_ins_ext_insert_movewide» :=
  certify imm_law _ (by rfl) (by rfl)

theorem aligned_698 : Aligned .«movz_aarch64_instrs_integer_ins_ext_insert_movewide» :=
  certify imm_law _ (by rfl) (by rfl)

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
