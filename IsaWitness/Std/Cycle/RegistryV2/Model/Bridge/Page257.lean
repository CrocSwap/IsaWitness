/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
namespace Bridge

def SourceNames.page257 (r : Int) : Option (Key model) :=
  if r < 257 || r > 384 then none
  else
    if r < 321 then
      if r < 289 then
        if r < 273 then
          if r < 265 then
            if r < 261 then
              if r < 259 then
                if r < 258 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcmge_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_float_bulk_simd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcmgt_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_fp16_bulk_sisd"⟩
              else
                if r < 260 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcmgt_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_float_bulk_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcmgt_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_fp16_bulk_simd"⟩
            else
              if r < 263 then
                if r < 262 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcmgt_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_float_bulk_simd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcmle_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_fp16_bulk_sisd"⟩
              else
                if r < 264 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcmle_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_float_bulk_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcmle_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_fp16_bulk_simd"⟩
          else
            if r < 269 then
              if r < 267 then
                if r < 266 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcmle_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_float_bulk_simd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcmla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_fp_complex"⟩
              else
                if r < 268 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcmla_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_complex"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcmlt_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_fp16_lessthan_sisd"⟩
            else
              if r < 271 then
                if r < 270 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcmlt_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_float_lessthan_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcmlt_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_fp16_lessthan_simd"⟩
              else
                if r < 272 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcmlt_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_float_lessthan_simd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcmp_float_aarch64_instrs_float_compare_uncond"⟩
        else
          if r < 281 then
            if r < 277 then
              if r < 275 then
                if r < 274 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcmpe_float_aarch64_instrs_float_compare_uncond"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcsel_float_aarch64_instrs_float_move_fp_select"⟩
              else
                if r < 276 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcvt_float_aarch64_instrs_float_convert_fp"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcvtas_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_tieaway_sisd"⟩
            else
              if r < 279 then
                if r < 278 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcvtas_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_tieaway_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcvtas_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_tieaway_simd"⟩
              else
                if r < 280 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcvtas_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_tieaway_simd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcvtau_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_tieaway_sisd"⟩
          else
            if r < 285 then
              if r < 283 then
                if r < 282 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcvtau_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_tieaway_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcvtau_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_tieaway_simd"⟩
              else
                if r < 284 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcvtau_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_tieaway_simd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcvtas_float_aarch64_instrs_float_convert_int"⟩
            else
              if r < 287 then
                if r < 286 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcvtau_float_aarch64_instrs_float_convert_int"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcvtms_float_aarch64_instrs_float_convert_int"⟩
              else
                if r < 288 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcvtmu_float_aarch64_instrs_float_convert_int"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcvtns_float_aarch64_instrs_float_convert_int"⟩
      else
        if r < 305 then
          if r < 297 then
            if r < 293 then
              if r < 291 then
                if r < 290 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcvtnu_float_aarch64_instrs_float_convert_int"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcvtps_float_aarch64_instrs_float_convert_int"⟩
              else
                if r < 292 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcvtpu_float_aarch64_instrs_float_convert_int"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcvtzs_float_int_aarch64_instrs_float_convert_int"⟩
            else
              if r < 295 then
                if r < 294 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcvtzu_float_int_aarch64_instrs_float_convert_int"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fjcvtzs_aarch64_instrs_float_convert_int"⟩
              else
                if r < 296 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fmov_float_gen_aarch64_instrs_float_convert_int"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_scvtf_float_int_aarch64_instrs_float_convert_int"⟩
          else
            if r < 301 then
              if r < 299 then
                if r < 298 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_ucvtf_float_int_aarch64_instrs_float_convert_int"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcvtl_advsimd_aarch64_instrs_vector_arithmetic_unary_float_widen"⟩
              else
                if r < 300 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd"⟩
            else
              if r < 303 then
                if r < 302 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd"⟩
              else
                if r < 304 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd"⟩
        else
          if r < 313 then
            if r < 309 then
              if r < 307 then
                if r < 306 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd"⟩
              else
                if r < 308 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd"⟩
            else
              if r < 311 then
                if r < 310 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd"⟩
              else
                if r < 312 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd"⟩
          else
            if r < 317 then
              if r < 315 then
                if r < 314 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd"⟩
              else
                if r < 316 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcvtps_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcvtps_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd"⟩
            else
              if r < 319 then
                if r < 318 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcvtps_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcvtps_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd"⟩
              else
                if r < 320 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcvtpu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcvtpu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd"⟩
    else
      if r < 353 then
        if r < 337 then
          if r < 329 then
            if r < 325 then
              if r < 323 then
                if r < 322 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcvtpu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcvtpu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd"⟩
              else
                if r < 324 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcvtzs_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcvtzs_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd"⟩
            else
              if r < 327 then
                if r < 326 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcvtzs_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcvtzs_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd"⟩
              else
                if r < 328 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcvtzu_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcvtzu_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd"⟩
          else
            if r < 333 then
              if r < 331 then
                if r < 330 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcvtzu_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcvtzu_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd"⟩
              else
                if r < 332 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcvtn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_narrow"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcvtxn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_xtn_sisd"⟩
            else
              if r < 335 then
                if r < 334 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcvtxn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_xtn_simd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcvtzs_float_fix_aarch64_instrs_float_convert_fix"⟩
              else
                if r < 336 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcvtzu_float_fix_aarch64_instrs_float_convert_fix"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_scvtf_float_fix_aarch64_instrs_float_convert_fix"⟩
        else
          if r < 345 then
            if r < 341 then
              if r < 339 then
                if r < 338 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_ucvtf_float_fix_aarch64_instrs_float_convert_fix"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcvtzs_advsimd_fix_aarch64_instrs_vector_shift_conv_float_sisd"⟩
              else
                if r < 340 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcvtzs_advsimd_fix_aarch64_instrs_vector_shift_conv_float_simd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcvtzu_advsimd_fix_aarch64_instrs_vector_shift_conv_float_sisd"⟩
            else
              if r < 343 then
                if r < 342 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fcvtzu_advsimd_fix_aarch64_instrs_vector_shift_conv_float_simd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fdiv_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_div_fp16"⟩
              else
                if r < 344 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fdiv_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_div"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fdiv_float_aarch64_instrs_float_arithmetic_div"⟩
          else
            if r < 349 then
              if r < 347 then
                if r < 346 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fmadd_float_aarch64_instrs_float_arithmetic_mul_add_sub"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fmsub_float_aarch64_instrs_float_arithmetic_mul_add_sub"⟩
              else
                if r < 348 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fnmadd_float_aarch64_instrs_float_arithmetic_mul_add_sub"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fnmsub_float_aarch64_instrs_float_arithmetic_mul_add_sub"⟩
            else
              if r < 351 then
                if r < 350 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fmax_float_aarch64_instrs_float_arithmetic_max_min"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fmaxnm_float_aarch64_instrs_float_arithmetic_max_min"⟩
              else
                if r < 352 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fmin_float_aarch64_instrs_float_arithmetic_max_min"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fminnm_float_aarch64_instrs_float_arithmetic_max_min"⟩
      else
        if r < 369 then
          if r < 361 then
            if r < 357 then
              if r < 355 then
                if r < 354 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fmax_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_fp16_1985"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fmax_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_fp_1985"⟩
              else
                if r < 356 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fmaxp_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_fp16_1985"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fmaxp_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_fp_1985"⟩
            else
              if r < 359 then
                if r < 358 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fmin_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_fp16_1985"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fmin_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_fp_1985"⟩
              else
                if r < 360 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fminp_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_fp16_1985"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fminp_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_fp_1985"⟩
          else
            if r < 365 then
              if r < 363 then
                if r < 362 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fmaxnm_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_fp16_2008"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fmaxnm_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_fp_2008"⟩
              else
                if r < 364 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fmaxnmp_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_fp16_2008"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fmaxnmp_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_fp_2008"⟩
            else
              if r < 367 then
                if r < 366 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fminnm_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_fp16_2008"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fminnm_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_fp_2008"⟩
              else
                if r < 368 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fminnmp_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_fp16_2008"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fminnmp_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_fp_2008"⟩
        else
          if r < 377 then
            if r < 373 then
              if r < 371 then
                if r < 370 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fmaxnmp_advsimd_pair_aarch64_instrs_vector_reduce_fp16_maxnm_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fmaxnmp_advsimd_pair_aarch64_instrs_vector_reduce_fp_maxnm_sisd"⟩
              else
                if r < 372 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fminnmp_advsimd_pair_aarch64_instrs_vector_reduce_fp16_maxnm_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fminnmp_advsimd_pair_aarch64_instrs_vector_reduce_fp_maxnm_sisd"⟩
            else
              if r < 375 then
                if r < 374 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fmaxnmv_advsimd_aarch64_instrs_vector_reduce_fp16_maxnm_simd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fmaxnmv_advsimd_aarch64_instrs_vector_reduce_fp_maxnm_simd"⟩
              else
                if r < 376 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fminnmv_advsimd_aarch64_instrs_vector_reduce_fp16_maxnm_simd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fminnmv_advsimd_aarch64_instrs_vector_reduce_fp_maxnm_simd"⟩
          else
            if r < 381 then
              if r < 379 then
                if r < 378 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fmaxp_advsimd_pair_aarch64_instrs_vector_reduce_fp16_max_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fmaxp_advsimd_pair_aarch64_instrs_vector_reduce_fp_max_sisd"⟩
              else
                if r < 380 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fminp_advsimd_pair_aarch64_instrs_vector_reduce_fp16_max_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fminp_advsimd_pair_aarch64_instrs_vector_reduce_fp_max_sisd"⟩
            else
              if r < 383 then
                if r < 382 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fmaxv_advsimd_aarch64_instrs_vector_reduce_fp16_max_simd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fmaxv_advsimd_aarch64_instrs_vector_reduce_fp_max_simd"⟩
              else
                if r < 384 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fminv_advsimd_aarch64_instrs_vector_reduce_fp16_max_simd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fminv_advsimd_aarch64_instrs_vector_reduce_fp_max_simd"⟩

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
