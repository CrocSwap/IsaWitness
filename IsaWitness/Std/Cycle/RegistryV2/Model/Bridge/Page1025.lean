/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
namespace Bridge

def SourceNames.page1025 (r : Int) : Option (Key model) :=
  if r < 1025 || r > 1152 then none
  else
    if r < 1089 then
      if r < 1057 then
        if r < 1041 then
          if r < 1033 then
            if r < 1029 then
              if r < 1027 then
                if r < 1026 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_usdot_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_usdot"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_uzp1_advsimd_aarch64_instrs_vector_transfer_vector_permute_unzip"⟩
              else
                if r < 1028 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_uzp2_advsimd_aarch64_instrs_vector_transfer_vector_permute_unzip"⟩
                else
                  some ⟨"__DecodeA64_BranchExcSys", "decode_wfet_aarch64_instrs_system_sysinstwithreg_wfet"⟩
            else
              if r < 1031 then
                if r < 1030 then
                  some ⟨"__DecodeA64_BranchExcSys", "decode_wfit_aarch64_instrs_system_sysinstwithreg_wfit"⟩
                else
                  some ⟨"__DecodeA64_BranchExcSys", "decode_xaflag_aarch64_instrs_integer_flags_xaflag"⟩
              else
                if r < 1032 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_xar_advsimd_aarch64_instrs_vector_crypto_sha3_xar"⟩
                else
                  some ⟨"__DecodeA64_DataProcReg", "decode_xpac_aarch64_instrs_integer_pac_strip_dp_1src"⟩
          else
            if r < 1037 then
              if r < 1035 then
                if r < 1034 then
                  some ⟨"__DecodeA64_BranchExcSys", "decode_xpac_aarch64_instrs_integer_pac_strip_hint"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_xtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_nosat"⟩
              else
                if r < 1036 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_zip1_advsimd_aarch64_instrs_vector_transfer_vector_permute_zip"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_zip2_advsimd_aarch64_instrs_vector_transfer_vector_permute_zip"⟩
            else
              if r < 1039 then
                if r < 1038 then
                  some ⟨"__DecodeA64_SVE", "decode_FADD_Z_P_ZS__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_FSUB_Z_P_ZS__"⟩
              else
                if r < 1040 then
                  some ⟨"__DecodeA64_SVE", "decode_FMUL_Z_P_ZS__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_FSUBR_Z_P_ZS__"⟩
        else
          if r < 1049 then
            if r < 1045 then
              if r < 1043 then
                if r < 1042 then
                  some ⟨"__DecodeA64_SVE", "decode_FMAXNM_Z_P_ZS__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_FMINNM_Z_P_ZS__"⟩
              else
                if r < 1044 then
                  some ⟨"__DecodeA64_SVE", "decode_FMAX_Z_P_ZS__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_FMIN_Z_P_ZS__"⟩
            else
              if r < 1047 then
                if r < 1046 then
                  some ⟨"__DecodeA64_SVE", "decode_FCMGE_P_P_Z0__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_FCMGT_P_P_Z0__"⟩
              else
                if r < 1048 then
                  some ⟨"__DecodeA64_SVE", "decode_FCMLT_P_P_Z0__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_FCMLE_P_P_Z0__"⟩
          else
            if r < 1053 then
              if r < 1051 then
                if r < 1050 then
                  some ⟨"__DecodeA64_SVE", "decode_FCMEQ_P_P_Z0__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_FCMNE_P_P_Z0__"⟩
              else
                if r < 1052 then
                  some ⟨"__DecodeA64_SVE", "decode_FADDA_V_P_Z__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_FCVTZU_Z_P_Z_D2X"⟩
            else
              if r < 1055 then
                if r < 1054 then
                  some ⟨"__DecodeA64_SVE", "decode_FCVTZU_Z_P_Z_D2W"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_FCVTZU_Z_P_Z_S2W"⟩
              else
                if r < 1056 then
                  some ⟨"__DecodeA64_SVE", "decode_FCVTZU_Z_P_Z_S2X"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_FCVTZS_Z_P_Z_D2X"⟩
      else
        if r < 1073 then
          if r < 1065 then
            if r < 1061 then
              if r < 1059 then
                if r < 1058 then
                  some ⟨"__DecodeA64_SVE", "decode_FCVTZS_Z_P_Z_D2W"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_FCVTZS_Z_P_Z_S2W"⟩
              else
                if r < 1060 then
                  some ⟨"__DecodeA64_SVE", "decode_FCVTZS_Z_P_Z_S2X"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_FCVTZS_Z_P_Z_FP162H"⟩
            else
              if r < 1063 then
                if r < 1062 then
                  some ⟨"__DecodeA64_SVE", "decode_FCVTZS_Z_P_Z_FP162W"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_FCVTZS_Z_P_Z_FP162X"⟩
              else
                if r < 1064 then
                  some ⟨"__DecodeA64_SVE", "decode_FCVTZU_Z_P_Z_FP162H"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_FCVTZU_Z_P_Z_FP162W"⟩
          else
            if r < 1069 then
              if r < 1067 then
                if r < 1066 then
                  some ⟨"__DecodeA64_SVE", "decode_FCVTZU_Z_P_Z_FP162X"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SCVTF_Z_P_Z_H2FP16"⟩
              else
                if r < 1068 then
                  some ⟨"__DecodeA64_SVE", "decode_SCVTF_Z_P_Z_W2FP16"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SCVTF_Z_P_Z_X2FP16"⟩
            else
              if r < 1071 then
                if r < 1070 then
                  some ⟨"__DecodeA64_SVE", "decode_UCVTF_Z_P_Z_H2FP16"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_UCVTF_Z_P_Z_W2FP16"⟩
              else
                if r < 1072 then
                  some ⟨"__DecodeA64_SVE", "decode_UCVTF_Z_P_Z_X2FP16"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_FCVT_Z_P_Z_D2S"⟩
        else
          if r < 1081 then
            if r < 1077 then
              if r < 1075 then
                if r < 1074 then
                  some ⟨"__DecodeA64_SVE", "decode_FCVT_Z_P_Z_D2H"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_FCVT_Z_P_Z_S2D"⟩
              else
                if r < 1076 then
                  some ⟨"__DecodeA64_SVE", "decode_FCVT_Z_P_Z_H2D"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_FCVT_Z_P_Z_H2S"⟩
            else
              if r < 1079 then
                if r < 1078 then
                  some ⟨"__DecodeA64_SVE", "decode_FCVT_Z_P_Z_S2H"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_FRECPE_Z_Z__"⟩
              else
                if r < 1080 then
                  some ⟨"__DecodeA64_SVE", "decode_FRSQRTE_Z_Z__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_FRECPX_Z_P_Z__"⟩
          else
            if r < 1085 then
              if r < 1083 then
                if r < 1082 then
                  some ⟨"__DecodeA64_SVE", "decode_FSQRT_Z_P_Z__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_FRINTA_Z_P_Z__"⟩
              else
                if r < 1084 then
                  some ⟨"__DecodeA64_SVE", "decode_FRINTI_Z_P_Z__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_FRINTM_Z_P_Z__"⟩
            else
              if r < 1087 then
                if r < 1086 then
                  some ⟨"__DecodeA64_SVE", "decode_FRINTN_Z_P_Z__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_FRINTP_Z_P_Z__"⟩
              else
                if r < 1088 then
                  some ⟨"__DecodeA64_SVE", "decode_FRINTX_Z_P_Z__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_FRINTZ_Z_P_Z__"⟩
    else
      if r < 1121 then
        if r < 1105 then
          if r < 1097 then
            if r < 1093 then
              if r < 1091 then
                if r < 1090 then
                  some ⟨"__DecodeA64_SVE", "decode_UCVTF_Z_P_Z_X2S"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_UCVTF_Z_P_Z_X2D"⟩
              else
                if r < 1092 then
                  some ⟨"__DecodeA64_SVE", "decode_UCVTF_Z_P_Z_W2S"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_UCVTF_Z_P_Z_W2D"⟩
            else
              if r < 1095 then
                if r < 1094 then
                  some ⟨"__DecodeA64_SVE", "decode_SCVTF_Z_P_Z_X2S"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SCVTF_Z_P_Z_X2D"⟩
              else
                if r < 1096 then
                  some ⟨"__DecodeA64_SVE", "decode_SCVTF_Z_P_Z_W2S"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SCVTF_Z_P_Z_W2D"⟩
          else
            if r < 1101 then
              if r < 1099 then
                if r < 1098 then
                  some ⟨"__DecodeA64_SVE", "decode_FABD_Z_P_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_FADD_Z_P_ZZ__"⟩
              else
                if r < 1100 then
                  some ⟨"__DecodeA64_SVE", "decode_FDIV_Z_P_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_FDIVR_Z_P_ZZ__"⟩
            else
              if r < 1103 then
                if r < 1102 then
                  some ⟨"__DecodeA64_SVE", "decode_FMAXNM_Z_P_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_FMINNM_Z_P_ZZ__"⟩
              else
                if r < 1104 then
                  some ⟨"__DecodeA64_SVE", "decode_FMAX_Z_P_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_FMIN_Z_P_ZZ__"⟩
        else
          if r < 1113 then
            if r < 1109 then
              if r < 1107 then
                if r < 1106 then
                  some ⟨"__DecodeA64_SVE", "decode_FMUL_Z_P_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_FMULX_Z_P_ZZ__"⟩
              else
                if r < 1108 then
                  some ⟨"__DecodeA64_SVE", "decode_FSCALE_Z_P_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_FSUB_Z_P_ZZ__"⟩
            else
              if r < 1111 then
                if r < 1110 then
                  some ⟨"__DecodeA64_SVE", "decode_FSUBR_Z_P_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_FADDV_V_P_Z__"⟩
              else
                if r < 1112 then
                  some ⟨"__DecodeA64_SVE", "decode_FMAXNMV_V_P_Z__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_FMINNMV_V_P_Z__"⟩
          else
            if r < 1117 then
              if r < 1115 then
                if r < 1114 then
                  some ⟨"__DecodeA64_SVE", "decode_FMAXV_V_P_Z__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_FMINV_V_P_Z__"⟩
              else
                if r < 1116 then
                  some ⟨"__DecodeA64_SVE", "decode_FACGE_P_P_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_FACGT_P_P_ZZ__"⟩
            else
              if r < 1119 then
                if r < 1118 then
                  some ⟨"__DecodeA64_SVE", "decode_FCMUO_P_P_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_FCMGE_P_P_ZZ__"⟩
              else
                if r < 1120 then
                  some ⟨"__DecodeA64_SVE", "decode_FCMGT_P_P_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_FCMEQ_P_P_ZZ__"⟩
      else
        if r < 1137 then
          if r < 1129 then
            if r < 1125 then
              if r < 1123 then
                if r < 1122 then
                  some ⟨"__DecodeA64_SVE", "decode_FCMNE_P_P_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_FMLA_Z_P_ZZZ__"⟩
              else
                if r < 1124 then
                  some ⟨"__DecodeA64_SVE", "decode_FMLS_Z_P_ZZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_FNMLA_Z_P_ZZZ__"⟩
            else
              if r < 1127 then
                if r < 1126 then
                  some ⟨"__DecodeA64_SVE", "decode_FNMLS_Z_P_ZZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_FMAD_Z_P_ZZZ__"⟩
              else
                if r < 1128 then
                  some ⟨"__DecodeA64_SVE", "decode_FMSB_Z_P_ZZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_FNMAD_Z_P_ZZZ__"⟩
          else
            if r < 1133 then
              if r < 1131 then
                if r < 1130 then
                  some ⟨"__DecodeA64_SVE", "decode_FNMSB_Z_P_ZZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_FADD_Z_ZZ__"⟩
              else
                if r < 1132 then
                  some ⟨"__DecodeA64_SVE", "decode_FMUL_Z_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_FSUB_Z_ZZ__"⟩
            else
              if r < 1135 then
                if r < 1134 then
                  some ⟨"__DecodeA64_SVE", "decode_FTSMUL_Z_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_FRECPS_Z_ZZ__"⟩
              else
                if r < 1136 then
                  some ⟨"__DecodeA64_SVE", "decode_FRSQRTS_Z_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_FTSSEL_Z_ZZ__"⟩
        else
          if r < 1145 then
            if r < 1141 then
              if r < 1139 then
                if r < 1138 then
                  some ⟨"__DecodeA64_SVE", "decode_FEXPA_Z_Z__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_FTMAD_Z_ZZI__"⟩
              else
                if r < 1140 then
                  some ⟨"__DecodeA64_SVE", "decode_FCADD_Z_P_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_FCMLA_Z_P_ZZZ__"⟩
            else
              if r < 1143 then
                if r < 1142 then
                  some ⟨"__DecodeA64_SVE", "decode_FCMLA_Z_ZZZi_H"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_FCMLA_Z_ZZZi_S"⟩
              else
                if r < 1144 then
                  some ⟨"__DecodeA64_SVE", "decode_FMUL_Z_ZZi_H"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_FMLA_Z_ZZZi_H"⟩
          else
            if r < 1149 then
              if r < 1147 then
                if r < 1146 then
                  some ⟨"__DecodeA64_SVE", "decode_FMLS_Z_ZZZi_H"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_FMUL_Z_ZZi_S"⟩
              else
                if r < 1148 then
                  some ⟨"__DecodeA64_SVE", "decode_FMLA_Z_ZZZi_S"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_FMLS_Z_ZZZi_S"⟩
            else
              if r < 1151 then
                if r < 1150 then
                  some ⟨"__DecodeA64_SVE", "decode_FMUL_Z_ZZi_D"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_FMLA_Z_ZZZi_D"⟩
              else
                if r < 1152 then
                  some ⟨"__DecodeA64_SVE", "decode_FMLS_Z_ZZZi_D"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_FADDP_Z_P_ZZ__"⟩

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
