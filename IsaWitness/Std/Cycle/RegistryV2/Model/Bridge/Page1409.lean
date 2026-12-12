/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
namespace Bridge

def SourceNames.page1409 (r : Int) : Option (Key model) :=
  if r < 1409 || r > 1536 then none
  else
    if r < 1473 then
      if r < 1441 then
        if r < 1425 then
          if r < 1417 then
            if r < 1413 then
              if r < 1411 then
                if r < 1410 then
                  some ⟨"__DecodeA64_SVE", "decode_UZP2_P_PP__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_ZIP1_P_PP__"⟩
              else
                if r < 1412 then
                  some ⟨"__DecodeA64_SVE", "decode_ZIP2_P_PP__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_REV_Z_Z__"⟩
            else
              if r < 1415 then
                if r < 1414 then
                  some ⟨"__DecodeA64_SVE", "decode_TBL_Z_ZZ_1"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_TBL_Z_ZZ_2"⟩
              else
                if r < 1416 then
                  some ⟨"__DecodeA64_SVE", "decode_TRN1_Z_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_TRN2_Z_ZZ__"⟩
          else
            if r < 1421 then
              if r < 1419 then
                if r < 1418 then
                  some ⟨"__DecodeA64_SVE", "decode_UZP1_Z_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_UZP2_Z_ZZ__"⟩
              else
                if r < 1420 then
                  some ⟨"__DecodeA64_SVE", "decode_ZIP1_Z_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_ZIP2_Z_ZZ__"⟩
            else
              if r < 1423 then
                if r < 1422 then
                  some ⟨"__DecodeA64_SVE", "decode_TRN1_Z_ZZ_Q"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_TRN2_Z_ZZ_Q"⟩
              else
                if r < 1424 then
                  some ⟨"__DecodeA64_SVE", "decode_ZIP1_Z_ZZ_Q"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_ZIP2_Z_ZZ_Q"⟩
        else
          if r < 1433 then
            if r < 1429 then
              if r < 1427 then
                if r < 1426 then
                  some ⟨"__DecodeA64_SVE", "decode_UZP1_Z_ZZ_Q"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_UZP2_Z_ZZ_Q"⟩
              else
                if r < 1428 then
                  some ⟨"__DecodeA64_SVE", "decode_CLASTA_R_P_Z__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_CLASTB_R_P_Z__"⟩
            else
              if r < 1431 then
                if r < 1430 then
                  some ⟨"__DecodeA64_SVE", "decode_CLASTA_V_P_Z__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_CLASTB_V_P_Z__"⟩
              else
                if r < 1432 then
                  some ⟨"__DecodeA64_SVE", "decode_CLASTA_Z_P_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_CLASTB_Z_P_ZZ__"⟩
          else
            if r < 1437 then
              if r < 1435 then
                if r < 1434 then
                  some ⟨"__DecodeA64_SVE", "decode_COMPACT_Z_P_Z__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SPLICE_Z_P_ZZ_Des"⟩
              else
                if r < 1436 then
                  some ⟨"__DecodeA64_SVE", "decode_SPLICE_Z_P_ZZ_Con"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_EXT_Z_ZI_Des"⟩
            else
              if r < 1439 then
                if r < 1438 then
                  some ⟨"__DecodeA64_SVE", "decode_EXT_Z_ZI_Con"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_CPY_Z_P_R__"⟩
              else
                if r < 1440 then
                  some ⟨"__DecodeA64_SVE", "decode_CPY_Z_P_V__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_DUP_Z_Zi__"⟩
      else
        if r < 1457 then
          if r < 1449 then
            if r < 1445 then
              if r < 1443 then
                if r < 1442 then
                  some ⟨"__DecodeA64_SVE", "decode_DUP_Z_R__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LASTA_R_P_Z__"⟩
              else
                if r < 1444 then
                  some ⟨"__DecodeA64_SVE", "decode_LASTB_R_P_Z__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LASTA_V_P_Z__"⟩
            else
              if r < 1447 then
                if r < 1446 then
                  some ⟨"__DecodeA64_SVE", "decode_LASTB_V_P_Z__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_PUNPKLO_P_P__"⟩
              else
                if r < 1448 then
                  some ⟨"__DecodeA64_SVE", "decode_PUNPKHI_P_P__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_REVW_Z_Z__"⟩
          else
            if r < 1453 then
              if r < 1451 then
                if r < 1450 then
                  some ⟨"__DecodeA64_SVE", "decode_REVH_Z_Z__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_REVB_Z_Z__"⟩
              else
                if r < 1452 then
                  some ⟨"__DecodeA64_SVE", "decode_UUNPKLO_Z_Z__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_UUNPKHI_Z_Z__"⟩
            else
              if r < 1455 then
                if r < 1454 then
                  some ⟨"__DecodeA64_SVE", "decode_SUNPKLO_Z_Z__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SUNPKHI_Z_Z__"⟩
              else
                if r < 1456 then
                  some ⟨"__DecodeA64_SVE", "decode_SETFFR_F__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_PTRUE_P_S__"⟩
        else
          if r < 1465 then
            if r < 1461 then
              if r < 1459 then
                if r < 1458 then
                  some ⟨"__DecodeA64_SVE", "decode_PTRUES_P_S__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_PFALSE_P__"⟩
              else
                if r < 1460 then
                  some ⟨"__DecodeA64_SVE", "decode_RDFFR_P_F__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_WRFFR_F_P__"⟩
            else
              if r < 1463 then
                if r < 1462 then
                  some ⟨"__DecodeA64_SVE", "decode_RDFFR_P_P_F__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_RDFFRS_P_P_F__"⟩
              else
                if r < 1464 then
                  some ⟨"__DecodeA64_SVE", "decode_PTEST__P_P__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_BRKA_P_P_P__"⟩
          else
            if r < 1469 then
              if r < 1467 then
                if r < 1466 then
                  some ⟨"__DecodeA64_SVE", "decode_BRKAS_P_P_P_Z"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_BRKB_P_P_P__"⟩
              else
                if r < 1468 then
                  some ⟨"__DecodeA64_SVE", "decode_BRKBS_P_P_P_Z"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_AND_P_P_PP_Z"⟩
            else
              if r < 1471 then
                if r < 1470 then
                  some ⟨"__DecodeA64_SVE", "decode_ANDS_P_P_PP_Z"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_BIC_P_P_PP_Z"⟩
              else
                if r < 1472 then
                  some ⟨"__DecodeA64_SVE", "decode_BICS_P_P_PP_Z"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_EOR_P_P_PP_Z"⟩
    else
      if r < 1505 then
        if r < 1489 then
          if r < 1481 then
            if r < 1477 then
              if r < 1475 then
                if r < 1474 then
                  some ⟨"__DecodeA64_SVE", "decode_EORS_P_P_PP_Z"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_NAND_P_P_PP_Z"⟩
              else
                if r < 1476 then
                  some ⟨"__DecodeA64_SVE", "decode_NANDS_P_P_PP_Z"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_NOR_P_P_PP_Z"⟩
            else
              if r < 1479 then
                if r < 1478 then
                  some ⟨"__DecodeA64_SVE", "decode_NORS_P_P_PP_Z"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_ORN_P_P_PP_Z"⟩
              else
                if r < 1480 then
                  some ⟨"__DecodeA64_SVE", "decode_ORNS_P_P_PP_Z"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_ORR_P_P_PP_Z"⟩
          else
            if r < 1485 then
              if r < 1483 then
                if r < 1482 then
                  some ⟨"__DecodeA64_SVE", "decode_ORRS_P_P_PP_Z"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SEL_P_P_PP__"⟩
              else
                if r < 1484 then
                  some ⟨"__DecodeA64_SVE", "decode_PFIRST_P_P_P__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_PNEXT_P_P_P__"⟩
            else
              if r < 1487 then
                if r < 1486 then
                  some ⟨"__DecodeA64_SVE", "decode_RDVL_R_I__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SEL_Z_P_ZZ__"⟩
              else
                if r < 1488 then
                  some ⟨"__DecodeA64_SVE", "decode_LSL_Z_ZI__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LSR_Z_ZI__"⟩
        else
          if r < 1497 then
            if r < 1493 then
              if r < 1491 then
                if r < 1490 then
                  some ⟨"__DecodeA64_SVE", "decode_ASR_Z_ZI__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_ASRD_Z_P_ZI__"⟩
              else
                if r < 1492 then
                  some ⟨"__DecodeA64_SVE", "decode_LSL_Z_P_ZI__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LSR_Z_P_ZI__"⟩
            else
              if r < 1495 then
                if r < 1494 then
                  some ⟨"__DecodeA64_SVE", "decode_ASR_Z_P_ZI__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LSL_Z_ZW__"⟩
              else
                if r < 1496 then
                  some ⟨"__DecodeA64_SVE", "decode_LSR_Z_ZW__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_ASR_Z_ZW__"⟩
          else
            if r < 1501 then
              if r < 1499 then
                if r < 1498 then
                  some ⟨"__DecodeA64_SVE", "decode_LSL_Z_P_ZW__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LSR_Z_P_ZW__"⟩
              else
                if r < 1500 then
                  some ⟨"__DecodeA64_SVE", "decode_ASR_Z_P_ZW__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_ABS_Z_P_Z__"⟩
            else
              if r < 1503 then
                if r < 1502 then
                  some ⟨"__DecodeA64_SVE", "decode_CLS_Z_P_Z__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_CLZ_Z_P_Z__"⟩
              else
                if r < 1504 then
                  some ⟨"__DecodeA64_SVE", "decode_CNOT_Z_P_Z__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_CNT_Z_P_Z__"⟩
      else
        if r < 1521 then
          if r < 1513 then
            if r < 1509 then
              if r < 1507 then
                if r < 1506 then
                  some ⟨"__DecodeA64_SVE", "decode_FABS_Z_P_Z__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_FNEG_Z_P_Z__"⟩
              else
                if r < 1508 then
                  some ⟨"__DecodeA64_SVE", "decode_NEG_Z_P_Z__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_NOT_Z_P_Z__"⟩
            else
              if r < 1511 then
                if r < 1510 then
                  some ⟨"__DecodeA64_SVE", "decode_RBIT_Z_P_Z__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_UQADD_Z_ZZ__"⟩
              else
                if r < 1512 then
                  some ⟨"__DecodeA64_SVE", "decode_SQADD_Z_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_UQSUB_Z_ZZ__"⟩
          else
            if r < 1517 then
              if r < 1515 then
                if r < 1514 then
                  some ⟨"__DecodeA64_SVE", "decode_SQSUB_Z_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_UQADD_Z_ZI__"⟩
              else
                if r < 1516 then
                  some ⟨"__DecodeA64_SVE", "decode_SQADD_Z_ZI__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_UQSUB_Z_ZI__"⟩
            else
              if r < 1519 then
                if r < 1518 then
                  some ⟨"__DecodeA64_SVE", "decode_SQSUB_Z_ZI__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_BRKPA_P_P_PP__"⟩
              else
                if r < 1520 then
                  some ⟨"__DecodeA64_SVE", "decode_BRKPAS_P_P_PP__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_BRKPB_P_P_PP__"⟩
        else
          if r < 1529 then
            if r < 1525 then
              if r < 1523 then
                if r < 1522 then
                  some ⟨"__DecodeA64_SVE", "decode_BRKPBS_P_P_PP__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_BRKN_P_P_PP__"⟩
              else
                if r < 1524 then
                  some ⟨"__DecodeA64_SVE", "decode_BRKNS_P_P_PP__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_INSR_Z_V__"⟩
            else
              if r < 1527 then
                if r < 1526 then
                  some ⟨"__DecodeA64_SVE", "decode_INSR_Z_R__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SDOT_Z_ZZZ__"⟩
              else
                if r < 1528 then
                  some ⟨"__DecodeA64_SVE", "decode_SDOT_Z_ZZZi_S"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SDOT_Z_ZZZi_D"⟩
          else
            if r < 1533 then
              if r < 1531 then
                if r < 1530 then
                  some ⟨"__DecodeA64_SVE", "decode_UDOT_Z_ZZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_UDOT_Z_ZZZi_S"⟩
              else
                if r < 1532 then
                  some ⟨"__DecodeA64_SVE", "decode_UDOT_Z_ZZZi_D"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_USDOT_Z_ZZZ_S"⟩
            else
              if r < 1535 then
                if r < 1534 then
                  some ⟨"__DecodeA64_SVE", "decode_USDOT_Z_ZZZi_S"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SUDOT_Z_ZZZi_S"⟩
              else
                if r < 1536 then
                  some ⟨"__DecodeA64_SVE", "decode_SDOT_Z32_ZZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SDOT_Z32_ZZZi__"⟩

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
