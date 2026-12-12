/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
namespace Bridge

def SourceNames.page1153 (r : Int) : Option (Key model) :=
  if r < 1153 || r > 1280 then none
  else
    if r < 1217 then
      if r < 1185 then
        if r < 1169 then
          if r < 1161 then
            if r < 1157 then
              if r < 1155 then
                if r < 1154 then
                  some ⟨"__DecodeA64_SVE", "decode_FMAXNMP_Z_P_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_FMAXP_Z_P_ZZ__"⟩
              else
                if r < 1156 then
                  some ⟨"__DecodeA64_SVE", "decode_FMINNMP_Z_P_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_FMINP_Z_P_ZZ__"⟩
            else
              if r < 1159 then
                if r < 1158 then
                  some ⟨"__DecodeA64_SVE", "decode_FMLALB_Z_ZZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_FMLALT_Z_ZZZ__"⟩
              else
                if r < 1160 then
                  some ⟨"__DecodeA64_SVE", "decode_FMLSLB_Z_ZZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_FMLSLT_Z_ZZZ__"⟩
          else
            if r < 1165 then
              if r < 1163 then
                if r < 1162 then
                  some ⟨"__DecodeA64_SVE", "decode_FMLALB_Z_ZZZi_S"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_FMLALT_Z_ZZZi_S"⟩
              else
                if r < 1164 then
                  some ⟨"__DecodeA64_SVE", "decode_FMLSLB_Z_ZZZi_S"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_FMLSLT_Z_ZZZi_S"⟩
            else
              if r < 1167 then
                if r < 1166 then
                  some ⟨"__DecodeA64_SVE", "decode_BFMLALB_Z_ZZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_BFMLALT_Z_ZZZ__"⟩
              else
                if r < 1168 then
                  some ⟨"__DecodeA64_SVE", "decode_BFMLSLB_Z_ZZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_BFMLSLT_Z_ZZZ__"⟩
        else
          if r < 1177 then
            if r < 1173 then
              if r < 1171 then
                if r < 1170 then
                  some ⟨"__DecodeA64_SVE", "decode_BFMLALB_Z_ZZZi__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_BFMLALT_Z_ZZZi__"⟩
              else
                if r < 1172 then
                  some ⟨"__DecodeA64_SVE", "decode_BFMLSLB_Z_ZZZi__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_BFMLSLT_Z_ZZZi__"⟩
            else
              if r < 1175 then
                if r < 1174 then
                  some ⟨"__DecodeA64_SVE", "decode_BFDOT_Z_ZZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_BFDOT_Z_ZZZi__"⟩
              else
                if r < 1176 then
                  some ⟨"__DecodeA64_SVE", "decode_FDOT_Z_ZZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_FDOT_Z_ZZZi__"⟩
          else
            if r < 1181 then
              if r < 1179 then
                if r < 1178 then
                  some ⟨"__DecodeA64_SVE", "decode_BFCVT_Z_P_Z_S2BF"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_BFCVTNT_Z_P_Z_S2BF"⟩
              else
                if r < 1180 then
                  some ⟨"__DecodeA64_SVE", "decode_FMMLA_Z_ZZZ_S"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_FMMLA_Z_ZZZ_D"⟩
            else
              if r < 1183 then
                if r < 1182 then
                  some ⟨"__DecodeA64_SVE", "decode_BFMMLA_Z_ZZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_FLOGB_Z_P_Z__"⟩
              else
                if r < 1184 then
                  some ⟨"__DecodeA64_SVE", "decode_FCVTNT_Z_P_Z_D2S"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_FCVTNT_Z_P_Z_S2H"⟩
      else
        if r < 1201 then
          if r < 1193 then
            if r < 1189 then
              if r < 1187 then
                if r < 1186 then
                  some ⟨"__DecodeA64_SVE", "decode_FCVTLT_Z_P_Z_S2D"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_FCVTLT_Z_P_Z_H2S"⟩
              else
                if r < 1188 then
                  some ⟨"__DecodeA64_SVE", "decode_FCVTX_Z_P_Z_D2S"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_FCVTXNT_Z_P_Z_D2S"⟩
            else
              if r < 1191 then
                if r < 1190 then
                  some ⟨"__DecodeA64_SVE", "decode_FCLAMP_Z_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_FADDQV_Z_P_Z__"⟩
              else
                if r < 1192 then
                  some ⟨"__DecodeA64_SVE", "decode_FMAXNMQV_Z_P_Z__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_FMINNMQV_Z_P_Z__"⟩
          else
            if r < 1197 then
              if r < 1195 then
                if r < 1194 then
                  some ⟨"__DecodeA64_SVE", "decode_FMAXQV_Z_P_Z__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_FMINQV_Z_P_Z__"⟩
              else
                if r < 1196 then
                  some ⟨"__DecodeA64_SVE", "decode_BFADD_Z_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_BFMUL_Z_ZZ__"⟩
            else
              if r < 1199 then
                if r < 1198 then
                  some ⟨"__DecodeA64_SVE", "decode_BFSUB_Z_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_BFADD_Z_P_ZZ__"⟩
              else
                if r < 1200 then
                  some ⟨"__DecodeA64_SVE", "decode_BFMUL_Z_P_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_BFSUB_Z_P_ZZ__"⟩
        else
          if r < 1209 then
            if r < 1205 then
              if r < 1203 then
                if r < 1202 then
                  some ⟨"__DecodeA64_SVE", "decode_BFMLA_Z_P_ZZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_BFMLS_Z_P_ZZZ__"⟩
              else
                if r < 1204 then
                  some ⟨"__DecodeA64_SVE", "decode_BFMLA_Z_ZZZi_H"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_BFMLS_Z_ZZZi_H"⟩
            else
              if r < 1207 then
                if r < 1206 then
                  some ⟨"__DecodeA64_SVE", "decode_BFMUL_Z_ZZi_H"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_BFMAXNM_Z_P_ZZ__"⟩
              else
                if r < 1208 then
                  some ⟨"__DecodeA64_SVE", "decode_BFMINNM_Z_P_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_BFMAX_Z_P_ZZ__"⟩
          else
            if r < 1213 then
              if r < 1211 then
                if r < 1210 then
                  some ⟨"__DecodeA64_SVE", "decode_BFMIN_Z_P_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_BFCLAMP_Z_ZZ__"⟩
              else
                if r < 1212 then
                  some ⟨"__DecodeA64_SVE", "decode_ADR_Z_AZ_D_u32_scaled"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_ADR_Z_AZ_D_s32_scaled"⟩
            else
              if r < 1215 then
                if r < 1214 then
                  some ⟨"__DecodeA64_SVE", "decode_ADR_Z_AZ_SD_same_scaled"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_ADD_Z_ZI__"⟩
              else
                if r < 1216 then
                  some ⟨"__DecodeA64_SVE", "decode_SUB_Z_ZI__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SUBR_Z_ZI__"⟩
    else
      if r < 1249 then
        if r < 1233 then
          if r < 1225 then
            if r < 1221 then
              if r < 1219 then
                if r < 1218 then
                  some ⟨"__DecodeA64_SVE", "decode_MUL_Z_ZI__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_UMAX_Z_ZI__"⟩
              else
                if r < 1220 then
                  some ⟨"__DecodeA64_SVE", "decode_SMAX_Z_ZI__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_UMIN_Z_ZI__"⟩
            else
              if r < 1223 then
                if r < 1222 then
                  some ⟨"__DecodeA64_SVE", "decode_SMIN_Z_ZI__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_ADDPL_R_RI__"⟩
              else
                if r < 1224 then
                  some ⟨"__DecodeA64_SVE", "decode_ADDVL_R_RI__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_ADD_Z_ZZ__"⟩
          else
            if r < 1229 then
              if r < 1227 then
                if r < 1226 then
                  some ⟨"__DecodeA64_SVE", "decode_AND_Z_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_BIC_Z_ZZ__"⟩
              else
                if r < 1228 then
                  some ⟨"__DecodeA64_SVE", "decode_EOR_Z_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_ORR_Z_ZZ__"⟩
            else
              if r < 1231 then
                if r < 1230 then
                  some ⟨"__DecodeA64_SVE", "decode_SUB_Z_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_ADD_Z_P_ZZ__"⟩
              else
                if r < 1232 then
                  some ⟨"__DecodeA64_SVE", "decode_AND_Z_P_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_BIC_Z_P_ZZ__"⟩
        else
          if r < 1241 then
            if r < 1237 then
              if r < 1235 then
                if r < 1234 then
                  some ⟨"__DecodeA64_SVE", "decode_EOR_Z_P_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LSL_Z_P_ZZ__"⟩
              else
                if r < 1236 then
                  some ⟨"__DecodeA64_SVE", "decode_LSLR_Z_P_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_MUL_Z_P_ZZ__"⟩
            else
              if r < 1239 then
                if r < 1238 then
                  some ⟨"__DecodeA64_SVE", "decode_ORR_Z_P_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SUB_Z_P_ZZ__"⟩
              else
                if r < 1240 then
                  some ⟨"__DecodeA64_SVE", "decode_SUBR_Z_P_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LSR_Z_P_ZZ__"⟩
          else
            if r < 1245 then
              if r < 1243 then
                if r < 1242 then
                  some ⟨"__DecodeA64_SVE", "decode_ASR_Z_P_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LSRR_Z_P_ZZ__"⟩
              else
                if r < 1244 then
                  some ⟨"__DecodeA64_SVE", "decode_ASRR_Z_P_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_UABD_Z_P_ZZ__"⟩
            else
              if r < 1247 then
                if r < 1246 then
                  some ⟨"__DecodeA64_SVE", "decode_SABD_Z_P_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_UDIV_Z_P_ZZ__"⟩
              else
                if r < 1248 then
                  some ⟨"__DecodeA64_SVE", "decode_SDIV_Z_P_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_UDIVR_Z_P_ZZ__"⟩
      else
        if r < 1265 then
          if r < 1257 then
            if r < 1253 then
              if r < 1251 then
                if r < 1250 then
                  some ⟨"__DecodeA64_SVE", "decode_SDIVR_Z_P_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_UMAX_Z_P_ZZ__"⟩
              else
                if r < 1252 then
                  some ⟨"__DecodeA64_SVE", "decode_SMAX_Z_P_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_UMIN_Z_P_ZZ__"⟩
            else
              if r < 1255 then
                if r < 1254 then
                  some ⟨"__DecodeA64_SVE", "decode_SMIN_Z_P_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_UMULH_Z_P_ZZ__"⟩
              else
                if r < 1256 then
                  some ⟨"__DecodeA64_SVE", "decode_SMULH_Z_P_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_WHILELO_P_P_RR__"⟩
          else
            if r < 1261 then
              if r < 1259 then
                if r < 1258 then
                  some ⟨"__DecodeA64_SVE", "decode_WHILELS_P_P_RR__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_WHILELT_P_P_RR__"⟩
              else
                if r < 1260 then
                  some ⟨"__DecodeA64_SVE", "decode_WHILELE_P_P_RR__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_WHILEHI_P_P_RR__"⟩
            else
              if r < 1263 then
                if r < 1262 then
                  some ⟨"__DecodeA64_SVE", "decode_WHILEHS_P_P_RR__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_WHILEGT_P_P_RR__"⟩
              else
                if r < 1264 then
                  some ⟨"__DecodeA64_SVE", "decode_WHILEGE_P_P_RR__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_CMPEQ_P_P_ZI__"⟩
        else
          if r < 1273 then
            if r < 1269 then
              if r < 1267 then
                if r < 1266 then
                  some ⟨"__DecodeA64_SVE", "decode_CMPNE_P_P_ZI__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_CMPHS_P_P_ZI__"⟩
              else
                if r < 1268 then
                  some ⟨"__DecodeA64_SVE", "decode_CMPHI_P_P_ZI__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_CMPLO_P_P_ZI__"⟩
            else
              if r < 1271 then
                if r < 1270 then
                  some ⟨"__DecodeA64_SVE", "decode_CMPLS_P_P_ZI__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_CMPGE_P_P_ZI__"⟩
              else
                if r < 1272 then
                  some ⟨"__DecodeA64_SVE", "decode_CMPGT_P_P_ZI__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_CMPLT_P_P_ZI__"⟩
          else
            if r < 1277 then
              if r < 1275 then
                if r < 1274 then
                  some ⟨"__DecodeA64_SVE", "decode_CMPLE_P_P_ZI__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_CMPEQ_P_P_ZW__"⟩
              else
                if r < 1276 then
                  some ⟨"__DecodeA64_SVE", "decode_CMPNE_P_P_ZW__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_CMPHS_P_P_ZW__"⟩
            else
              if r < 1279 then
                if r < 1278 then
                  some ⟨"__DecodeA64_SVE", "decode_CMPHI_P_P_ZW__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_CMPLO_P_P_ZW__"⟩
              else
                if r < 1280 then
                  some ⟨"__DecodeA64_SVE", "decode_CMPLS_P_P_ZW__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_CMPGE_P_P_ZW__"⟩

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
