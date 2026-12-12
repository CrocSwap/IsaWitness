/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
namespace Bridge

def SourceNames.page129 (r : Int) : Option (Key model) :=
  if r < 129 || r > 256 then none
  else
    if r < 193 then
      if r < 161 then
        if r < 145 then
          if r < 137 then
            if r < 133 then
              if r < 131 then
                if r < 130 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_cmeq_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_cmeq_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd"⟩
              else
                if r < 132 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_cmge_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_cmge_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd"⟩
            else
              if r < 135 then
                if r < 134 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_cmgt_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_cmgt_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd"⟩
              else
                if r < 136 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_cmle_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_cmle_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd"⟩
          else
            if r < 141 then
              if r < 139 then
                if r < 138 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_cmeq_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_cmeq_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_simd"⟩
              else
                if r < 140 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_cmtst_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_cmtst_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_simd"⟩
            else
              if r < 143 then
                if r < 142 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_cmge_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_cmge_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd"⟩
              else
                if r < 144 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_cmgt_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_cmgt_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd"⟩
        else
          if r < 153 then
            if r < 149 then
              if r < 147 then
                if r < 146 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_cmhi_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_cmhi_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd"⟩
              else
                if r < 148 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_cmhs_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_cmhs_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd"⟩
            else
              if r < 151 then
                if r < 150 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_cmlt_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_lessthan_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_cmlt_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_lessthan_simd"⟩
              else
                if r < 152 then
                  some ⟨"__DecodeA64_DataProcReg", "decode_cnt_aarch64_instrs_integer_arithmetic_unary_cnt"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_cnt_advsimd_aarch64_instrs_vector_arithmetic_unary_cnt"⟩
          else
            if r < 157 then
              if r < 155 then
                if r < 154 then
                  some ⟨"__DecodeA64_LoadStore", "decode_cpyp_aarch64_instrs_memory_mcpymset_cpy"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_cpypn_aarch64_instrs_memory_mcpymset_cpy"⟩
              else
                if r < 156 then
                  some ⟨"__DecodeA64_LoadStore", "decode_cpyprn_aarch64_instrs_memory_mcpymset_cpy"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_cpyprt_aarch64_instrs_memory_mcpymset_cpy"⟩
            else
              if r < 159 then
                if r < 158 then
                  some ⟨"__DecodeA64_LoadStore", "decode_cpyprtn_aarch64_instrs_memory_mcpymset_cpy"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_cpyprtrn_aarch64_instrs_memory_mcpymset_cpy"⟩
              else
                if r < 160 then
                  some ⟨"__DecodeA64_LoadStore", "decode_cpyprtwn_aarch64_instrs_memory_mcpymset_cpy"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_cpypt_aarch64_instrs_memory_mcpymset_cpy"⟩
      else
        if r < 177 then
          if r < 169 then
            if r < 165 then
              if r < 163 then
                if r < 162 then
                  some ⟨"__DecodeA64_LoadStore", "decode_cpyptn_aarch64_instrs_memory_mcpymset_cpy"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_cpyptrn_aarch64_instrs_memory_mcpymset_cpy"⟩
              else
                if r < 164 then
                  some ⟨"__DecodeA64_LoadStore", "decode_cpyptwn_aarch64_instrs_memory_mcpymset_cpy"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_cpypwn_aarch64_instrs_memory_mcpymset_cpy"⟩
            else
              if r < 167 then
                if r < 166 then
                  some ⟨"__DecodeA64_LoadStore", "decode_cpypwt_aarch64_instrs_memory_mcpymset_cpy"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_cpypwtn_aarch64_instrs_memory_mcpymset_cpy"⟩
              else
                if r < 168 then
                  some ⟨"__DecodeA64_LoadStore", "decode_cpypwtrn_aarch64_instrs_memory_mcpymset_cpy"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_cpypwtwn_aarch64_instrs_memory_mcpymset_cpy"⟩
          else
            if r < 173 then
              if r < 171 then
                if r < 170 then
                  some ⟨"__DecodeA64_LoadStore", "decode_cpyfp_aarch64_instrs_memory_mcpymset_cpyf"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_cpyfpn_aarch64_instrs_memory_mcpymset_cpyf"⟩
              else
                if r < 172 then
                  some ⟨"__DecodeA64_LoadStore", "decode_cpyfprn_aarch64_instrs_memory_mcpymset_cpyf"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_cpyfprt_aarch64_instrs_memory_mcpymset_cpyf"⟩
            else
              if r < 175 then
                if r < 174 then
                  some ⟨"__DecodeA64_LoadStore", "decode_cpyfprtn_aarch64_instrs_memory_mcpymset_cpyf"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_cpyfprtrn_aarch64_instrs_memory_mcpymset_cpyf"⟩
              else
                if r < 176 then
                  some ⟨"__DecodeA64_LoadStore", "decode_cpyfprtwn_aarch64_instrs_memory_mcpymset_cpyf"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_cpyfpt_aarch64_instrs_memory_mcpymset_cpyf"⟩
        else
          if r < 185 then
            if r < 181 then
              if r < 179 then
                if r < 178 then
                  some ⟨"__DecodeA64_LoadStore", "decode_cpyfptn_aarch64_instrs_memory_mcpymset_cpyf"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_cpyfptrn_aarch64_instrs_memory_mcpymset_cpyf"⟩
              else
                if r < 180 then
                  some ⟨"__DecodeA64_LoadStore", "decode_cpyfptwn_aarch64_instrs_memory_mcpymset_cpyf"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_cpyfpwn_aarch64_instrs_memory_mcpymset_cpyf"⟩
            else
              if r < 183 then
                if r < 182 then
                  some ⟨"__DecodeA64_LoadStore", "decode_cpyfpwt_aarch64_instrs_memory_mcpymset_cpyf"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_cpyfpwtn_aarch64_instrs_memory_mcpymset_cpyf"⟩
              else
                if r < 184 then
                  some ⟨"__DecodeA64_LoadStore", "decode_cpyfpwtrn_aarch64_instrs_memory_mcpymset_cpyf"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_cpyfpwtwn_aarch64_instrs_memory_mcpymset_cpyf"⟩
          else
            if r < 189 then
              if r < 187 then
                if r < 186 then
                  some ⟨"__DecodeA64_DataProcReg", "decode_crc32_aarch64_instrs_integer_crc"⟩
                else
                  some ⟨"__DecodeA64_DataProcReg", "decode_crc32c_aarch64_instrs_integer_crc"⟩
              else
                if r < 188 then
                  some ⟨"__DecodeA64_DataProcReg", "decode_csel_aarch64_instrs_integer_conditional_select"⟩
                else
                  some ⟨"__DecodeA64_DataProcReg", "decode_csinc_aarch64_instrs_integer_conditional_select"⟩
            else
              if r < 191 then
                if r < 190 then
                  some ⟨"__DecodeA64_DataProcReg", "decode_csinv_aarch64_instrs_integer_conditional_select"⟩
                else
                  some ⟨"__DecodeA64_DataProcReg", "decode_csneg_aarch64_instrs_integer_conditional_select"⟩
              else
                if r < 192 then
                  some ⟨"__DecodeA64_DataProcReg", "decode_ctz_aarch64_instrs_integer_arithmetic_unary_ctz"⟩
                else
                  some ⟨"__DecodeA64_BranchExcSys", "decode_dcps1_aarch64_instrs_system_exceptions_debug_exception"⟩
    else
      if r < 225 then
        if r < 209 then
          if r < 201 then
            if r < 197 then
              if r < 195 then
                if r < 194 then
                  some ⟨"__DecodeA64_BranchExcSys", "decode_dcps2_aarch64_instrs_system_exceptions_debug_exception"⟩
                else
                  some ⟨"__DecodeA64_BranchExcSys", "decode_dcps3_aarch64_instrs_system_exceptions_debug_exception"⟩
              else
                if r < 196 then
                  some ⟨"__DecodeA64_BranchExcSys", "decode_dmb_aarch64_instrs_system_barriers_dmb"⟩
                else
                  some ⟨"__DecodeA64_BranchExcSys", "decode_drps_aarch64_instrs_branch_unconditional_dret"⟩
            else
              if r < 199 then
                if r < 198 then
                  some ⟨"__DecodeA64_BranchExcSys", "decode_dsb_aarch64_instrs_system_barriers_dsb"⟩
                else
                  some ⟨"__DecodeA64_BranchExcSys", "decode_dsb_aarch64_instrs_system_barriers_dsb_nxs"⟩
              else
                if r < 200 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_dup_advsimd_elt_aarch64_instrs_vector_transfer_vector_cpy_dup_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_dup_advsimd_elt_aarch64_instrs_vector_transfer_vector_cpy_dup_simd"⟩
          else
            if r < 205 then
              if r < 203 then
                if r < 202 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_dup_advsimd_gen_aarch64_instrs_vector_transfer_integer_dup"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_eor3_advsimd_aarch64_instrs_vector_crypto_sha3_eor3"⟩
              else
                if r < 204 then
                  some ⟨"__DecodeA64_BranchExcSys", "decode_eret_aarch64_instrs_branch_unconditional_eret"⟩
                else
                  some ⟨"__DecodeA64_BranchExcSys", "decode_ereta_aarch64_instrs_branch_unconditional_eret"⟩
            else
              if r < 207 then
                if r < 206 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_ext_advsimd_aarch64_instrs_vector_transfer_vector_extract"⟩
                else
                  some ⟨"__DecodeA64_DataProcImm", "decode_extr_aarch64_instrs_integer_ins_ext_extract_immediate"⟩
              else
                if r < 208 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fabd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_fp16_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fabd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_fp_sisd"⟩
        else
          if r < 217 then
            if r < 213 then
              if r < 211 then
                if r < 210 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fabd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_fp16_simd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fabd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_fp_simd"⟩
              else
                if r < 212 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fabs_float_aarch64_instrs_float_arithmetic_unary"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fmov_float_aarch64_instrs_float_arithmetic_unary"⟩
            else
              if r < 215 then
                if r < 214 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fneg_float_aarch64_instrs_float_arithmetic_unary"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fsqrt_float_aarch64_instrs_float_arithmetic_unary"⟩
              else
                if r < 216 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fabs_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_fp16"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fabs_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_float"⟩
          else
            if r < 221 then
              if r < 219 then
                if r < 218 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fneg_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_fp16"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fneg_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_float"⟩
              else
                if r < 220 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_facge_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_fp16_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_facge_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_fp_sisd"⟩
            else
              if r < 223 then
                if r < 222 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_facge_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_fp16_simd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_facge_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_fp_simd"⟩
              else
                if r < 224 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_facgt_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_fp16_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_facgt_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_fp_sisd"⟩
      else
        if r < 241 then
          if r < 233 then
            if r < 229 then
              if r < 227 then
                if r < 226 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_facgt_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_fp16_simd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_facgt_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_fp_simd"⟩
              else
                if r < 228 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcmeq_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_fp16_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcmeq_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_fp_sisd"⟩
            else
              if r < 231 then
                if r < 230 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcmeq_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_fp16_simd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcmeq_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_fp_simd"⟩
              else
                if r < 232 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcmge_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_fp16_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcmge_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_fp_sisd"⟩
          else
            if r < 237 then
              if r < 235 then
                if r < 234 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcmge_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_fp16_simd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcmge_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_fp_simd"⟩
              else
                if r < 236 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcmgt_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_fp16_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcmgt_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_fp_sisd"⟩
            else
              if r < 239 then
                if r < 238 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcmgt_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_fp16_simd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcmgt_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_fp_simd"⟩
              else
                if r < 240 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_fp16"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_fp"⟩
        else
          if r < 249 then
            if r < 245 then
              if r < 243 then
                if r < 242 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_faddp_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_add_fp16"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_faddp_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_add_fp"⟩
              else
                if r < 244 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fadd_float_aarch64_instrs_float_arithmetic_add_sub"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fsub_float_aarch64_instrs_float_arithmetic_add_sub"⟩
            else
              if r < 247 then
                if r < 246 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_faddp_advsimd_pair_aarch64_instrs_vector_reduce_fp16_add_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_faddp_advsimd_pair_aarch64_instrs_vector_reduce_fp_add_sisd"⟩
              else
                if r < 248 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcadd_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_add_fp_complex"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fccmp_float_aarch64_instrs_float_compare_cond"⟩
          else
            if r < 253 then
              if r < 251 then
                if r < 250 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fccmpe_float_aarch64_instrs_float_compare_cond"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcmeq_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_fp16_bulk_sisd"⟩
              else
                if r < 252 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcmeq_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_float_bulk_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcmeq_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_fp16_bulk_simd"⟩
            else
              if r < 255 then
                if r < 254 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcmeq_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_float_bulk_simd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcmge_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_fp16_bulk_sisd"⟩
              else
                if r < 256 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcmge_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_float_bulk_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcmge_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_fp16_bulk_simd"⟩

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
