/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
namespace Bridge

def SourceNames.page1281 (r : Int) : Option (Key model) :=
  if r < 1281 || r > 1408 then none
  else
    if r < 1345 then
      if r < 1313 then
        if r < 1297 then
          if r < 1289 then
            if r < 1285 then
              if r < 1283 then
                if r < 1282 then
                  some ⟨"__DecodeA64_SVE", "decode_CMPGT_P_P_ZW__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_CMPLT_P_P_ZW__"⟩
              else
                if r < 1284 then
                  some ⟨"__DecodeA64_SVE", "decode_CMPLE_P_P_ZW__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_CMPEQ_P_P_ZZ__"⟩
            else
              if r < 1287 then
                if r < 1286 then
                  some ⟨"__DecodeA64_SVE", "decode_CMPNE_P_P_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_CMPGE_P_P_ZZ__"⟩
              else
                if r < 1288 then
                  some ⟨"__DecodeA64_SVE", "decode_CMPGT_P_P_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_CMPHS_P_P_ZZ__"⟩
          else
            if r < 1293 then
              if r < 1291 then
                if r < 1290 then
                  some ⟨"__DecodeA64_SVE", "decode_CMPHI_P_P_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_DECP_R_P_R__"⟩
              else
                if r < 1292 then
                  some ⟨"__DecodeA64_SVE", "decode_INCP_R_P_R__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_UQINCP_R_P_R_UW"⟩
            else
              if r < 1295 then
                if r < 1294 then
                  some ⟨"__DecodeA64_SVE", "decode_SQINCP_R_P_R_SX"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_UQINCP_R_P_R_X"⟩
              else
                if r < 1296 then
                  some ⟨"__DecodeA64_SVE", "decode_SQINCP_R_P_R_X"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_UQDECP_R_P_R_UW"⟩
        else
          if r < 1305 then
            if r < 1301 then
              if r < 1299 then
                if r < 1298 then
                  some ⟨"__DecodeA64_SVE", "decode_SQDECP_R_P_R_SX"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_UQDECP_R_P_R_X"⟩
              else
                if r < 1300 then
                  some ⟨"__DecodeA64_SVE", "decode_SQDECP_R_P_R_X"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_DECP_Z_P_Z__"⟩
            else
              if r < 1303 then
                if r < 1302 then
                  some ⟨"__DecodeA64_SVE", "decode_INCP_Z_P_Z__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_UQINCP_Z_P_Z__"⟩
              else
                if r < 1304 then
                  some ⟨"__DecodeA64_SVE", "decode_SQINCP_Z_P_Z__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_UQDECP_Z_P_Z__"⟩
          else
            if r < 1309 then
              if r < 1307 then
                if r < 1306 then
                  some ⟨"__DecodeA64_SVE", "decode_SQDECP_Z_P_Z__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_DECB_R_RS__"⟩
              else
                if r < 1308 then
                  some ⟨"__DecodeA64_SVE", "decode_DECH_R_RS__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_DECW_R_RS__"⟩
            else
              if r < 1311 then
                if r < 1310 then
                  some ⟨"__DecodeA64_SVE", "decode_DECD_R_RS__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_INCB_R_RS__"⟩
              else
                if r < 1312 then
                  some ⟨"__DecodeA64_SVE", "decode_INCH_R_RS__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_INCW_R_RS__"⟩
      else
        if r < 1329 then
          if r < 1321 then
            if r < 1317 then
              if r < 1315 then
                if r < 1314 then
                  some ⟨"__DecodeA64_SVE", "decode_INCD_R_RS__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_UQINCB_R_RS_UW"⟩
              else
                if r < 1316 then
                  some ⟨"__DecodeA64_SVE", "decode_UQINCH_R_RS_UW"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_UQINCW_R_RS_UW"⟩
            else
              if r < 1319 then
                if r < 1318 then
                  some ⟨"__DecodeA64_SVE", "decode_UQINCD_R_RS_UW"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SQINCB_R_RS_SX"⟩
              else
                if r < 1320 then
                  some ⟨"__DecodeA64_SVE", "decode_SQINCH_R_RS_SX"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SQINCW_R_RS_SX"⟩
          else
            if r < 1325 then
              if r < 1323 then
                if r < 1322 then
                  some ⟨"__DecodeA64_SVE", "decode_SQINCD_R_RS_SX"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_UQINCB_R_RS_X"⟩
              else
                if r < 1324 then
                  some ⟨"__DecodeA64_SVE", "decode_UQINCH_R_RS_X"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_UQINCW_R_RS_X"⟩
            else
              if r < 1327 then
                if r < 1326 then
                  some ⟨"__DecodeA64_SVE", "decode_UQINCD_R_RS_X"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SQINCB_R_RS_X"⟩
              else
                if r < 1328 then
                  some ⟨"__DecodeA64_SVE", "decode_SQINCH_R_RS_X"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SQINCW_R_RS_X"⟩
        else
          if r < 1337 then
            if r < 1333 then
              if r < 1331 then
                if r < 1330 then
                  some ⟨"__DecodeA64_SVE", "decode_SQINCD_R_RS_X"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_UQDECB_R_RS_UW"⟩
              else
                if r < 1332 then
                  some ⟨"__DecodeA64_SVE", "decode_UQDECH_R_RS_UW"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_UQDECW_R_RS_UW"⟩
            else
              if r < 1335 then
                if r < 1334 then
                  some ⟨"__DecodeA64_SVE", "decode_UQDECD_R_RS_UW"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SQDECB_R_RS_SX"⟩
              else
                if r < 1336 then
                  some ⟨"__DecodeA64_SVE", "decode_SQDECH_R_RS_SX"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SQDECW_R_RS_SX"⟩
          else
            if r < 1341 then
              if r < 1339 then
                if r < 1338 then
                  some ⟨"__DecodeA64_SVE", "decode_SQDECD_R_RS_SX"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_UQDECB_R_RS_X"⟩
              else
                if r < 1340 then
                  some ⟨"__DecodeA64_SVE", "decode_UQDECH_R_RS_X"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_UQDECW_R_RS_X"⟩
            else
              if r < 1343 then
                if r < 1342 then
                  some ⟨"__DecodeA64_SVE", "decode_UQDECD_R_RS_X"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SQDECB_R_RS_X"⟩
              else
                if r < 1344 then
                  some ⟨"__DecodeA64_SVE", "decode_SQDECH_R_RS_X"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SQDECW_R_RS_X"⟩
    else
      if r < 1377 then
        if r < 1361 then
          if r < 1353 then
            if r < 1349 then
              if r < 1347 then
                if r < 1346 then
                  some ⟨"__DecodeA64_SVE", "decode_SQDECD_R_RS_X"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_CNTB_R_S__"⟩
              else
                if r < 1348 then
                  some ⟨"__DecodeA64_SVE", "decode_CNTH_R_S__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_CNTW_R_S__"⟩
            else
              if r < 1351 then
                if r < 1350 then
                  some ⟨"__DecodeA64_SVE", "decode_CNTD_R_S__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_DECH_Z_ZS__"⟩
              else
                if r < 1352 then
                  some ⟨"__DecodeA64_SVE", "decode_DECW_Z_ZS__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_DECD_Z_ZS__"⟩
          else
            if r < 1357 then
              if r < 1355 then
                if r < 1354 then
                  some ⟨"__DecodeA64_SVE", "decode_INCH_Z_ZS__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_INCW_Z_ZS__"⟩
              else
                if r < 1356 then
                  some ⟨"__DecodeA64_SVE", "decode_INCD_Z_ZS__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_UQINCH_Z_ZS__"⟩
            else
              if r < 1359 then
                if r < 1358 then
                  some ⟨"__DecodeA64_SVE", "decode_UQINCW_Z_ZS__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_UQINCD_Z_ZS__"⟩
              else
                if r < 1360 then
                  some ⟨"__DecodeA64_SVE", "decode_SQINCH_Z_ZS__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SQINCW_Z_ZS__"⟩
        else
          if r < 1369 then
            if r < 1365 then
              if r < 1363 then
                if r < 1362 then
                  some ⟨"__DecodeA64_SVE", "decode_SQINCD_Z_ZS__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_UQDECH_Z_ZS__"⟩
              else
                if r < 1364 then
                  some ⟨"__DecodeA64_SVE", "decode_UQDECW_Z_ZS__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_UQDECD_Z_ZS__"⟩
            else
              if r < 1367 then
                if r < 1366 then
                  some ⟨"__DecodeA64_SVE", "decode_SQDECH_Z_ZS__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SQDECW_Z_ZS__"⟩
              else
                if r < 1368 then
                  some ⟨"__DecodeA64_SVE", "decode_SQDECD_Z_ZS__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_CTERMEQ_RR__"⟩
          else
            if r < 1373 then
              if r < 1371 then
                if r < 1370 then
                  some ⟨"__DecodeA64_SVE", "decode_CTERMNE_RR__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_FDUP_Z_I__"⟩
              else
                if r < 1372 then
                  some ⟨"__DecodeA64_SVE", "decode_FCPY_Z_P_I__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_DUP_Z_I__"⟩
            else
              if r < 1375 then
                if r < 1374 then
                  some ⟨"__DecodeA64_SVE", "decode_CPY_Z_P_I__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_CPY_Z_O_I__"⟩
              else
                if r < 1376 then
                  some ⟨"__DecodeA64_SVE", "decode_DUPM_Z_I__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_UXTB_Z_P_Z__"⟩
      else
        if r < 1393 then
          if r < 1385 then
            if r < 1381 then
              if r < 1379 then
                if r < 1378 then
                  some ⟨"__DecodeA64_SVE", "decode_UXTH_Z_P_Z__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_UXTW_Z_P_Z__"⟩
              else
                if r < 1380 then
                  some ⟨"__DecodeA64_SVE", "decode_SXTB_Z_P_Z__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SXTH_Z_P_Z__"⟩
            else
              if r < 1383 then
                if r < 1382 then
                  some ⟨"__DecodeA64_SVE", "decode_SXTW_Z_P_Z__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_ANDV_R_P_Z__"⟩
              else
                if r < 1384 then
                  some ⟨"__DecodeA64_SVE", "decode_EORV_R_P_Z__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_ORV_R_P_Z__"⟩
          else
            if r < 1389 then
              if r < 1387 then
                if r < 1386 then
                  some ⟨"__DecodeA64_SVE", "decode_SADDV_R_P_Z__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_UADDV_R_P_Z__"⟩
              else
                if r < 1388 then
                  some ⟨"__DecodeA64_SVE", "decode_UMAXV_R_P_Z__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SMAXV_R_P_Z__"⟩
            else
              if r < 1391 then
                if r < 1390 then
                  some ⟨"__DecodeA64_SVE", "decode_UMINV_R_P_Z__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SMINV_R_P_Z__"⟩
              else
                if r < 1392 then
                  some ⟨"__DecodeA64_SVE", "decode_INDEX_Z_II__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_INDEX_Z_IR__"⟩
        else
          if r < 1401 then
            if r < 1397 then
              if r < 1395 then
                if r < 1394 then
                  some ⟨"__DecodeA64_SVE", "decode_INDEX_Z_RI__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_INDEX_Z_RR__"⟩
              else
                if r < 1396 then
                  some ⟨"__DecodeA64_SVE", "decode_AND_Z_ZI__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_EOR_Z_ZI__"⟩
            else
              if r < 1399 then
                if r < 1398 then
                  some ⟨"__DecodeA64_SVE", "decode_ORR_Z_ZI__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_MAD_Z_P_ZZZ__"⟩
              else
                if r < 1400 then
                  some ⟨"__DecodeA64_SVE", "decode_MSB_Z_P_ZZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_MLA_Z_P_ZZZ__"⟩
          else
            if r < 1405 then
              if r < 1403 then
                if r < 1402 then
                  some ⟨"__DecodeA64_SVE", "decode_MLS_Z_P_ZZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_MOVPRFX_Z_Z__"⟩
              else
                if r < 1404 then
                  some ⟨"__DecodeA64_SVE", "decode_MOVPRFX_Z_P_Z__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_CNTP_R_P_P__"⟩
            else
              if r < 1407 then
                if r < 1406 then
                  some ⟨"__DecodeA64_SVE", "decode_REV_P_P__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_TRN1_P_PP__"⟩
              else
                if r < 1408 then
                  some ⟨"__DecodeA64_SVE", "decode_TRN2_P_PP__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_UZP1_P_PP__"⟩

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
