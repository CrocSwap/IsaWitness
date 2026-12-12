/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
namespace Bridge

def SourceNames.page1537 (r : Int) : Option (Key model) :=
  if r < 1537 || r > 1664 then none
  else
    if r < 1601 then
      if r < 1569 then
        if r < 1553 then
          if r < 1545 then
            if r < 1541 then
              if r < 1539 then
                if r < 1538 then
                  some ⟨"__DecodeA64_SVE", "decode_UDOT_Z32_ZZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_UDOT_Z32_ZZZi__"⟩
              else
                if r < 1540 then
                  some ⟨"__DecodeA64_SVE", "decode_SQABS_Z_P_Z__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SQNEG_Z_P_Z__"⟩
            else
              if r < 1543 then
                if r < 1542 then
                  some ⟨"__DecodeA64_SVE", "decode_SQDMULH_Z_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SQRDMULH_Z_ZZ__"⟩
              else
                if r < 1544 then
                  some ⟨"__DecodeA64_SVE", "decode_SQRDMLAH_Z_ZZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SQRDMLSH_Z_ZZZ__"⟩
          else
            if r < 1549 then
              if r < 1547 then
                if r < 1546 then
                  some ⟨"__DecodeA64_SVE", "decode_ADDP_Z_P_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_UMAXP_Z_P_ZZ__"⟩
              else
                if r < 1548 then
                  some ⟨"__DecodeA64_SVE", "decode_SMAXP_Z_P_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_UMINP_Z_P_ZZ__"⟩
            else
              if r < 1551 then
                if r < 1550 then
                  some ⟨"__DecodeA64_SVE", "decode_SMINP_Z_P_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SADALP_Z_P_Z__"⟩
              else
                if r < 1552 then
                  some ⟨"__DecodeA64_SVE", "decode_UADALP_Z_P_Z__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SHRNB_Z_ZI__"⟩
        else
          if r < 1561 then
            if r < 1557 then
              if r < 1555 then
                if r < 1554 then
                  some ⟨"__DecodeA64_SVE", "decode_SHRNT_Z_ZI__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_RSHRNB_Z_ZI__"⟩
              else
                if r < 1556 then
                  some ⟨"__DecodeA64_SVE", "decode_RSHRNT_Z_ZI__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SQSHRNB_Z_ZI__"⟩
            else
              if r < 1559 then
                if r < 1558 then
                  some ⟨"__DecodeA64_SVE", "decode_SQSHRNT_Z_ZI__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_UQSHRNB_Z_ZI__"⟩
              else
                if r < 1560 then
                  some ⟨"__DecodeA64_SVE", "decode_UQSHRNT_Z_ZI__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SQRSHRNB_Z_ZI__"⟩
          else
            if r < 1565 then
              if r < 1563 then
                if r < 1562 then
                  some ⟨"__DecodeA64_SVE", "decode_SQRSHRNT_Z_ZI__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_UQRSHRNB_Z_ZI__"⟩
              else
                if r < 1564 then
                  some ⟨"__DecodeA64_SVE", "decode_UQRSHRNT_Z_ZI__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SQSHRUNB_Z_ZI__"⟩
            else
              if r < 1567 then
                if r < 1566 then
                  some ⟨"__DecodeA64_SVE", "decode_SQSHRUNT_Z_ZI__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SQRSHRUNB_Z_ZI__"⟩
              else
                if r < 1568 then
                  some ⟨"__DecodeA64_SVE", "decode_SQRSHRUNT_Z_ZI__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SRSHR_Z_P_ZI__"⟩
      else
        if r < 1585 then
          if r < 1577 then
            if r < 1573 then
              if r < 1571 then
                if r < 1570 then
                  some ⟨"__DecodeA64_SVE", "decode_URSHR_Z_P_ZI__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SQSHL_Z_P_ZI__"⟩
              else
                if r < 1572 then
                  some ⟨"__DecodeA64_SVE", "decode_UQSHL_Z_P_ZI__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SQSHLU_Z_P_ZI__"⟩
            else
              if r < 1575 then
                if r < 1574 then
                  some ⟨"__DecodeA64_SVE", "decode_SSHLLB_Z_ZI__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SSHLLT_Z_ZI__"⟩
              else
                if r < 1576 then
                  some ⟨"__DecodeA64_SVE", "decode_USHLLB_Z_ZI__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_USHLLT_Z_ZI__"⟩
          else
            if r < 1581 then
              if r < 1579 then
                if r < 1578 then
                  some ⟨"__DecodeA64_SVE", "decode_SQXTNB_Z_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_UQXTNB_Z_ZZ__"⟩
              else
                if r < 1580 then
                  some ⟨"__DecodeA64_SVE", "decode_SQXTUNB_Z_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SQXTNT_Z_ZZ__"⟩
            else
              if r < 1583 then
                if r < 1582 then
                  some ⟨"__DecodeA64_SVE", "decode_UQXTNT_Z_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SQXTUNT_Z_ZZ__"⟩
              else
                if r < 1584 then
                  some ⟨"__DecodeA64_SVE", "decode_SMULLT_Z_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SMULLB_Z_ZZ__"⟩
        else
          if r < 1593 then
            if r < 1589 then
              if r < 1587 then
                if r < 1586 then
                  some ⟨"__DecodeA64_SVE", "decode_UMULLT_Z_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_UMULLB_Z_ZZ__"⟩
              else
                if r < 1588 then
                  some ⟨"__DecodeA64_SVE", "decode_SQDMULLT_Z_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SQDMULLB_Z_ZZ__"⟩
            else
              if r < 1591 then
                if r < 1590 then
                  some ⟨"__DecodeA64_SVE", "decode_SMLALT_Z_ZZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SMLALB_Z_ZZZ__"⟩
              else
                if r < 1592 then
                  some ⟨"__DecodeA64_SVE", "decode_UMLALT_Z_ZZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_UMLALB_Z_ZZZ__"⟩
          else
            if r < 1597 then
              if r < 1595 then
                if r < 1594 then
                  some ⟨"__DecodeA64_SVE", "decode_SQDMLALT_Z_ZZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SQDMLALB_Z_ZZZ__"⟩
              else
                if r < 1596 then
                  some ⟨"__DecodeA64_SVE", "decode_SMLSLT_Z_ZZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SMLSLB_Z_ZZZ__"⟩
            else
              if r < 1599 then
                if r < 1598 then
                  some ⟨"__DecodeA64_SVE", "decode_UMLSLT_Z_ZZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_UMLSLB_Z_ZZZ__"⟩
              else
                if r < 1600 then
                  some ⟨"__DecodeA64_SVE", "decode_SQDMLSLT_Z_ZZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SQDMLSLB_Z_ZZZ__"⟩
    else
      if r < 1633 then
        if r < 1617 then
          if r < 1609 then
            if r < 1605 then
              if r < 1603 then
                if r < 1602 then
                  some ⟨"__DecodeA64_SVE", "decode_SABALT_Z_ZZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SABALB_Z_ZZZ__"⟩
              else
                if r < 1604 then
                  some ⟨"__DecodeA64_SVE", "decode_UABALT_Z_ZZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_UABALB_Z_ZZZ__"⟩
            else
              if r < 1607 then
                if r < 1606 then
                  some ⟨"__DecodeA64_SVE", "decode_SABA_Z_ZZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_UABA_Z_ZZZ__"⟩
              else
                if r < 1608 then
                  some ⟨"__DecodeA64_SVE", "decode_SADDWT_Z_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SADDWB_Z_ZZ__"⟩
          else
            if r < 1613 then
              if r < 1611 then
                if r < 1610 then
                  some ⟨"__DecodeA64_SVE", "decode_UADDWT_Z_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_UADDWB_Z_ZZ__"⟩
              else
                if r < 1612 then
                  some ⟨"__DecodeA64_SVE", "decode_SSUBWT_Z_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SSUBWB_Z_ZZ__"⟩
            else
              if r < 1615 then
                if r < 1614 then
                  some ⟨"__DecodeA64_SVE", "decode_USUBWT_Z_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_USUBWB_Z_ZZ__"⟩
              else
                if r < 1616 then
                  some ⟨"__DecodeA64_SVE", "decode_PMUL_Z_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_PMULLT_Z_ZZ__"⟩
        else
          if r < 1625 then
            if r < 1621 then
              if r < 1619 then
                if r < 1618 then
                  some ⟨"__DecodeA64_SVE", "decode_PMULLB_Z_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_PMULLT_Z_ZZ_Q"⟩
              else
                if r < 1620 then
                  some ⟨"__DecodeA64_SVE", "decode_PMULLB_Z_ZZ_Q"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SQSHL_Z_P_ZZ__"⟩
            else
              if r < 1623 then
                if r < 1622 then
                  some ⟨"__DecodeA64_SVE", "decode_UQSHL_Z_P_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SRSHL_Z_P_ZZ__"⟩
              else
                if r < 1624 then
                  some ⟨"__DecodeA64_SVE", "decode_URSHL_Z_P_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SQRSHL_Z_P_ZZ__"⟩
          else
            if r < 1629 then
              if r < 1627 then
                if r < 1626 then
                  some ⟨"__DecodeA64_SVE", "decode_UQRSHL_Z_P_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SQSHLR_Z_P_ZZ__"⟩
              else
                if r < 1628 then
                  some ⟨"__DecodeA64_SVE", "decode_UQSHLR_Z_P_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SRSHLR_Z_P_ZZ__"⟩
            else
              if r < 1631 then
                if r < 1630 then
                  some ⟨"__DecodeA64_SVE", "decode_URSHLR_Z_P_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SQRSHLR_Z_P_ZZ__"⟩
              else
                if r < 1632 then
                  some ⟨"__DecodeA64_SVE", "decode_UQRSHLR_Z_P_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_ADDHNB_Z_ZZ__"⟩
      else
        if r < 1649 then
          if r < 1641 then
            if r < 1637 then
              if r < 1635 then
                if r < 1634 then
                  some ⟨"__DecodeA64_SVE", "decode_ADDHNT_Z_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SUBHNB_Z_ZZ__"⟩
              else
                if r < 1636 then
                  some ⟨"__DecodeA64_SVE", "decode_SUBHNT_Z_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_RADDHNB_Z_ZZ__"⟩
            else
              if r < 1639 then
                if r < 1638 then
                  some ⟨"__DecodeA64_SVE", "decode_RADDHNT_Z_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_RSUBHNB_Z_ZZ__"⟩
              else
                if r < 1640 then
                  some ⟨"__DecodeA64_SVE", "decode_RSUBHNT_Z_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SABDLB_Z_ZZ__"⟩
          else
            if r < 1645 then
              if r < 1643 then
                if r < 1642 then
                  some ⟨"__DecodeA64_SVE", "decode_SABDLT_Z_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_UABDLB_Z_ZZ__"⟩
              else
                if r < 1644 then
                  some ⟨"__DecodeA64_SVE", "decode_UABDLT_Z_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SADDLB_Z_ZZ__"⟩
            else
              if r < 1647 then
                if r < 1646 then
                  some ⟨"__DecodeA64_SVE", "decode_SADDLT_Z_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SSUBLB_Z_ZZ__"⟩
              else
                if r < 1648 then
                  some ⟨"__DecodeA64_SVE", "decode_SSUBLT_Z_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_UADDLB_Z_ZZ__"⟩
        else
          if r < 1657 then
            if r < 1653 then
              if r < 1651 then
                if r < 1650 then
                  some ⟨"__DecodeA64_SVE", "decode_UADDLT_Z_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_USUBLB_Z_ZZ__"⟩
              else
                if r < 1652 then
                  some ⟨"__DecodeA64_SVE", "decode_USUBLT_Z_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SADDLBT_Z_ZZ__"⟩
            else
              if r < 1655 then
                if r < 1654 then
                  some ⟨"__DecodeA64_SVE", "decode_SSUBLBT_Z_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SSUBLTB_Z_ZZ__"⟩
              else
                if r < 1656 then
                  some ⟨"__DecodeA64_SVE", "decode_CADD_Z_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SQCADD_Z_ZZ__"⟩
          else
            if r < 1661 then
              if r < 1659 then
                if r < 1658 then
                  some ⟨"__DecodeA64_SVE", "decode_CMLA_Z_ZZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_CMLA_Z_ZZZi_H"⟩
              else
                if r < 1660 then
                  some ⟨"__DecodeA64_SVE", "decode_CMLA_Z_ZZZi_S"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SQRDCMLAH_Z_ZZZ__"⟩
            else
              if r < 1663 then
                if r < 1662 then
                  some ⟨"__DecodeA64_SVE", "decode_SQRDCMLAH_Z_ZZZi_H"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SQRDCMLAH_Z_ZZZi_S"⟩
              else
                if r < 1664 then
                  some ⟨"__DecodeA64_SVE", "decode_MUL_Z_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_MUL_Z_ZZi_H"⟩

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
