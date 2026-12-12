/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
namespace Bridge

def SourceNames.page1665 (r : Int) : Option (Key model) :=
  if r < 1665 || r > 1792 then none
  else
    if r < 1729 then
      if r < 1697 then
        if r < 1681 then
          if r < 1673 then
            if r < 1669 then
              if r < 1667 then
                if r < 1666 then
                  some ⟨"__DecodeA64_SVE", "decode_MUL_Z_ZZi_S"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_MUL_Z_ZZi_D"⟩
              else
                if r < 1668 then
                  some ⟨"__DecodeA64_SVE", "decode_MLA_Z_ZZZi_H"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_MLA_Z_ZZZi_S"⟩
            else
              if r < 1671 then
                if r < 1670 then
                  some ⟨"__DecodeA64_SVE", "decode_MLA_Z_ZZZi_D"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_MLS_Z_ZZZi_H"⟩
              else
                if r < 1672 then
                  some ⟨"__DecodeA64_SVE", "decode_MLS_Z_ZZZi_S"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_MLS_Z_ZZZi_D"⟩
          else
            if r < 1677 then
              if r < 1675 then
                if r < 1674 then
                  some ⟨"__DecodeA64_SVE", "decode_SMULLB_Z_ZZi_S"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SMULLB_Z_ZZi_D"⟩
              else
                if r < 1676 then
                  some ⟨"__DecodeA64_SVE", "decode_SMULLT_Z_ZZi_S"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SMULLT_Z_ZZi_D"⟩
            else
              if r < 1679 then
                if r < 1678 then
                  some ⟨"__DecodeA64_SVE", "decode_UMULLB_Z_ZZi_S"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_UMULLB_Z_ZZi_D"⟩
              else
                if r < 1680 then
                  some ⟨"__DecodeA64_SVE", "decode_UMULLT_Z_ZZi_S"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_UMULLT_Z_ZZi_D"⟩
        else
          if r < 1689 then
            if r < 1685 then
              if r < 1683 then
                if r < 1682 then
                  some ⟨"__DecodeA64_SVE", "decode_SMLALB_Z_ZZZi_S"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SMLALB_Z_ZZZi_D"⟩
              else
                if r < 1684 then
                  some ⟨"__DecodeA64_SVE", "decode_SMLALT_Z_ZZZi_S"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SMLALT_Z_ZZZi_D"⟩
            else
              if r < 1687 then
                if r < 1686 then
                  some ⟨"__DecodeA64_SVE", "decode_UMLALB_Z_ZZZi_S"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_UMLALB_Z_ZZZi_D"⟩
              else
                if r < 1688 then
                  some ⟨"__DecodeA64_SVE", "decode_UMLALT_Z_ZZZi_S"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_UMLALT_Z_ZZZi_D"⟩
          else
            if r < 1693 then
              if r < 1691 then
                if r < 1690 then
                  some ⟨"__DecodeA64_SVE", "decode_SMLSLB_Z_ZZZi_S"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SMLSLB_Z_ZZZi_D"⟩
              else
                if r < 1692 then
                  some ⟨"__DecodeA64_SVE", "decode_SMLSLT_Z_ZZZi_S"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SMLSLT_Z_ZZZi_D"⟩
            else
              if r < 1695 then
                if r < 1694 then
                  some ⟨"__DecodeA64_SVE", "decode_UMLSLB_Z_ZZZi_S"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_UMLSLB_Z_ZZZi_D"⟩
              else
                if r < 1696 then
                  some ⟨"__DecodeA64_SVE", "decode_UMLSLT_Z_ZZZi_S"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_UMLSLT_Z_ZZZi_D"⟩
      else
        if r < 1713 then
          if r < 1705 then
            if r < 1701 then
              if r < 1699 then
                if r < 1698 then
                  some ⟨"__DecodeA64_SVE", "decode_SQDMULLB_Z_ZZi_S"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SQDMULLB_Z_ZZi_D"⟩
              else
                if r < 1700 then
                  some ⟨"__DecodeA64_SVE", "decode_SQDMULLT_Z_ZZi_S"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SQDMULLT_Z_ZZi_D"⟩
            else
              if r < 1703 then
                if r < 1702 then
                  some ⟨"__DecodeA64_SVE", "decode_SQDMLALB_Z_ZZZi_S"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SQDMLALB_Z_ZZZi_D"⟩
              else
                if r < 1704 then
                  some ⟨"__DecodeA64_SVE", "decode_SQDMLALT_Z_ZZZi_S"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SQDMLALT_Z_ZZZi_D"⟩
          else
            if r < 1709 then
              if r < 1707 then
                if r < 1706 then
                  some ⟨"__DecodeA64_SVE", "decode_SQDMLSLB_Z_ZZZi_S"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SQDMLSLB_Z_ZZZi_D"⟩
              else
                if r < 1708 then
                  some ⟨"__DecodeA64_SVE", "decode_SQDMLSLT_Z_ZZZi_S"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SQDMLSLT_Z_ZZZi_D"⟩
            else
              if r < 1711 then
                if r < 1710 then
                  some ⟨"__DecodeA64_SVE", "decode_SQDMLALBT_Z_ZZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SQDMLSLBT_Z_ZZZ__"⟩
              else
                if r < 1712 then
                  some ⟨"__DecodeA64_SVE", "decode_SQRDMULH_Z_ZZi_H"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SQRDMULH_Z_ZZi_S"⟩
        else
          if r < 1721 then
            if r < 1717 then
              if r < 1715 then
                if r < 1714 then
                  some ⟨"__DecodeA64_SVE", "decode_SQRDMULH_Z_ZZi_D"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SQRDMLAH_Z_ZZZi_H"⟩
              else
                if r < 1716 then
                  some ⟨"__DecodeA64_SVE", "decode_SQRDMLAH_Z_ZZZi_S"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SQRDMLAH_Z_ZZZi_D"⟩
            else
              if r < 1719 then
                if r < 1718 then
                  some ⟨"__DecodeA64_SVE", "decode_SQRDMLSH_Z_ZZZi_H"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SQRDMLSH_Z_ZZZi_S"⟩
              else
                if r < 1720 then
                  some ⟨"__DecodeA64_SVE", "decode_SQRDMLSH_Z_ZZZi_D"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SHADD_Z_P_ZZ__"⟩
          else
            if r < 1725 then
              if r < 1723 then
                if r < 1722 then
                  some ⟨"__DecodeA64_SVE", "decode_SHSUB_Z_P_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SHSUBR_Z_P_ZZ__"⟩
              else
                if r < 1724 then
                  some ⟨"__DecodeA64_SVE", "decode_SRHADD_Z_P_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_UHADD_Z_P_ZZ__"⟩
            else
              if r < 1727 then
                if r < 1726 then
                  some ⟨"__DecodeA64_SVE", "decode_UHSUB_Z_P_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_UHSUBR_Z_P_ZZ__"⟩
              else
                if r < 1728 then
                  some ⟨"__DecodeA64_SVE", "decode_URHADD_Z_P_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SQADD_Z_P_ZZ__"⟩
    else
      if r < 1761 then
        if r < 1745 then
          if r < 1737 then
            if r < 1733 then
              if r < 1731 then
                if r < 1730 then
                  some ⟨"__DecodeA64_SVE", "decode_UQADD_Z_P_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SQSUB_Z_P_ZZ__"⟩
              else
                if r < 1732 then
                  some ⟨"__DecodeA64_SVE", "decode_UQSUB_Z_P_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SQSUBR_Z_P_ZZ__"⟩
            else
              if r < 1735 then
                if r < 1734 then
                  some ⟨"__DecodeA64_SVE", "decode_UQSUBR_Z_P_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SUQADD_Z_P_ZZ__"⟩
              else
                if r < 1736 then
                  some ⟨"__DecodeA64_SVE", "decode_USQADD_Z_P_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SLI_Z_ZZI__"⟩
          else
            if r < 1741 then
              if r < 1739 then
                if r < 1738 then
                  some ⟨"__DecodeA64_SVE", "decode_SRI_Z_ZZI__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_TBX_Z_ZZ__"⟩
              else
                if r < 1740 then
                  some ⟨"__DecodeA64_SVE", "decode_URECPE_Z_P_Z__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_URSQRTE_Z_P_Z__"⟩
            else
              if r < 1743 then
                if r < 1742 then
                  some ⟨"__DecodeA64_SVE", "decode_MATCH_P_P_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_NMATCH_P_P_ZZ__"⟩
              else
                if r < 1744 then
                  some ⟨"__DecodeA64_SVE", "decode_HISTCNT_Z_P_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_HISTSEG_Z_ZZ__"⟩
        else
          if r < 1753 then
            if r < 1749 then
              if r < 1747 then
                if r < 1746 then
                  some ⟨"__DecodeA64_SVE", "decode_WHILEWR_P_RR__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_WHILERW_P_RR__"⟩
              else
                if r < 1748 then
                  some ⟨"__DecodeA64_SVE", "decode_BDEP_Z_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_BEXT_Z_ZZ__"⟩
            else
              if r < 1751 then
                if r < 1750 then
                  some ⟨"__DecodeA64_SVE", "decode_BGRP_Z_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_EORBT_Z_ZZ__"⟩
              else
                if r < 1752 then
                  some ⟨"__DecodeA64_SVE", "decode_EORTB_Z_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_CDOT_Z_ZZZ__"⟩
          else
            if r < 1757 then
              if r < 1755 then
                if r < 1754 then
                  some ⟨"__DecodeA64_SVE", "decode_CDOT_Z_ZZZi_S"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_CDOT_Z_ZZZi_D"⟩
              else
                if r < 1756 then
                  some ⟨"__DecodeA64_SVE", "decode_SMMLA_Z_ZZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_UMMLA_Z_ZZZ__"⟩
            else
              if r < 1759 then
                if r < 1758 then
                  some ⟨"__DecodeA64_SVE", "decode_USMMLA_Z_ZZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SQDMULH_Z_ZZi_H"⟩
              else
                if r < 1760 then
                  some ⟨"__DecodeA64_SVE", "decode_SQDMULH_Z_ZZi_S"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SQDMULH_Z_ZZi_D"⟩
      else
        if r < 1777 then
          if r < 1769 then
            if r < 1765 then
              if r < 1763 then
                if r < 1762 then
                  some ⟨"__DecodeA64_SVE", "decode_SRSRA_Z_ZI__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SSRA_Z_ZI__"⟩
              else
                if r < 1764 then
                  some ⟨"__DecodeA64_SVE", "decode_URSRA_Z_ZI__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_USRA_Z_ZI__"⟩
            else
              if r < 1767 then
                if r < 1766 then
                  some ⟨"__DecodeA64_SVE", "decode_AESD_Z_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_AESE_Z_ZZ__"⟩
              else
                if r < 1768 then
                  some ⟨"__DecodeA64_SVE", "decode_AESIMC_Z_Z__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_AESMC_Z_Z__"⟩
          else
            if r < 1773 then
              if r < 1771 then
                if r < 1770 then
                  some ⟨"__DecodeA64_SVE", "decode_RAX1_Z_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SM4E_Z_ZZ__"⟩
              else
                if r < 1772 then
                  some ⟨"__DecodeA64_SVE", "decode_SM4EKEY_Z_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_XAR_Z_ZZI__"⟩
            else
              if r < 1775 then
                if r < 1774 then
                  some ⟨"__DecodeA64_SVE", "decode_BCAX_Z_ZZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_EOR3_Z_ZZZ__"⟩
              else
                if r < 1776 then
                  some ⟨"__DecodeA64_SVE", "decode_BSL_Z_ZZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_BSL1N_Z_ZZZ__"⟩
        else
          if r < 1785 then
            if r < 1781 then
              if r < 1779 then
                if r < 1778 then
                  some ⟨"__DecodeA64_SVE", "decode_BSL2N_Z_ZZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_NBSL_Z_ZZZ__"⟩
              else
                if r < 1780 then
                  some ⟨"__DecodeA64_SVE", "decode_ADCLB_Z_ZZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_ADCLT_Z_ZZZ__"⟩
            else
              if r < 1783 then
                if r < 1782 then
                  some ⟨"__DecodeA64_SVE", "decode_SBCLB_Z_ZZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SBCLT_Z_ZZZ__"⟩
              else
                if r < 1784 then
                  some ⟨"__DecodeA64_SVE", "decode_SMULH_Z_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_UMULH_Z_ZZ__"⟩
          else
            if r < 1789 then
              if r < 1787 then
                if r < 1786 then
                  some ⟨"__DecodeA64_SVE", "decode_SCLAMP_Z_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_UCLAMP_Z_ZZ__"⟩
              else
                if r < 1788 then
                  some ⟨"__DecodeA64_SVE", "decode_REVD_Z_P_Z__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_PSEL_P_PPi__"⟩
            else
              if r < 1791 then
                if r < 1790 then
                  some ⟨"__DecodeA64_SVE", "decode_WHILELO_PP_RR__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_WHILELS_PP_RR__"⟩
              else
                if r < 1792 then
                  some ⟨"__DecodeA64_SVE", "decode_WHILELT_PP_RR__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_WHILELE_PP_RR__"⟩

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
