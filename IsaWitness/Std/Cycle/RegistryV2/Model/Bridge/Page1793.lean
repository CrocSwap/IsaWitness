/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
namespace Bridge

def SourceNames.page1793 (r : Int) : Option (Key model) :=
  if r < 1793 || r > 1920 then none
  else
    if r < 1857 then
      if r < 1825 then
        if r < 1809 then
          if r < 1801 then
            if r < 1797 then
              if r < 1795 then
                if r < 1794 then
                  some ⟨"__DecodeA64_SVE", "decode_WHILEHI_PP_RR__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_WHILEHS_PP_RR__"⟩
              else
                if r < 1796 then
                  some ⟨"__DecodeA64_SVE", "decode_WHILEGT_PP_RR__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_WHILEGE_PP_RR__"⟩
            else
              if r < 1799 then
                if r < 1798 then
                  some ⟨"__DecodeA64_SVE", "decode_SQRSHRN_Z_MZ2__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SQRSHRUN_Z_MZ2__"⟩
              else
                if r < 1800 then
                  some ⟨"__DecodeA64_SVE", "decode_UQRSHRN_Z_MZ2__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_SQCVTN_Z_MZ2__"⟩
          else
            if r < 1805 then
              if r < 1803 then
                if r < 1802 then
                  some ⟨"__DecodeA64_SVE", "decode_SQCVTUN_Z_MZ2__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_UQCVTN_Z_MZ2__"⟩
              else
                if r < 1804 then
                  some ⟨"__DecodeA64_SVE", "decode_DUPQ_Z_Zi__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_EXTQ_Z_ZI_Des"⟩
            else
              if r < 1807 then
                if r < 1806 then
                  some ⟨"__DecodeA64_SVE", "decode_TBLQ_Z_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_TBXQ_Z_ZZ__"⟩
              else
                if r < 1808 then
                  some ⟨"__DecodeA64_SVE", "decode_UZPQ1_Z_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_UZPQ2_Z_ZZ__"⟩
        else
          if r < 1817 then
            if r < 1813 then
              if r < 1811 then
                if r < 1810 then
                  some ⟨"__DecodeA64_SVE", "decode_ZIPQ1_Z_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_ZIPQ2_Z_ZZ__"⟩
              else
                if r < 1812 then
                  some ⟨"__DecodeA64_SVE", "decode_ANDQV_Z_P_Z__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_EORQV_Z_P_Z__"⟩
            else
              if r < 1815 then
                if r < 1814 then
                  some ⟨"__DecodeA64_SVE", "decode_ORQV_Z_P_Z__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_ADDQV_Z_P_Z__"⟩
              else
                if r < 1816 then
                  some ⟨"__DecodeA64_SVE", "decode_SMAXQV_Z_P_Z__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_UMAXQV_Z_P_Z__"⟩
          else
            if r < 1821 then
              if r < 1819 then
                if r < 1818 then
                  some ⟨"__DecodeA64_SVE", "decode_SMINQV_Z_P_Z__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_UMINQV_Z_P_Z__"⟩
              else
                if r < 1820 then
                  some ⟨"__DecodeA64_SVE", "decode_PMOV_Z_PI_B"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_PMOV_Z_PI_H"⟩
            else
              if r < 1823 then
                if r < 1822 then
                  some ⟨"__DecodeA64_SVE", "decode_PMOV_Z_PI_S"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_PMOV_Z_PI_D"⟩
              else
                if r < 1824 then
                  some ⟨"__DecodeA64_SVE", "decode_PMOV_P_ZI_B"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_PMOV_P_ZI_H"⟩
      else
        if r < 1841 then
          if r < 1833 then
            if r < 1829 then
              if r < 1827 then
                if r < 1826 then
                  some ⟨"__DecodeA64_SVE", "decode_PMOV_P_ZI_S"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_PMOV_P_ZI_D"⟩
              else
                if r < 1828 then
                  some ⟨"__DecodeA64_SVE", "decode_PEXT_PN_RR__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_PEXT_PP_RR__"⟩
            else
              if r < 1831 then
                if r < 1830 then
                  some ⟨"__DecodeA64_SVE", "decode_PTRUE_PN_I__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_CNTP_R_PN__"⟩
              else
                if r < 1832 then
                  some ⟨"__DecodeA64_SVE", "decode_WHILELO_PN_RR__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_WHILELS_PN_RR__"⟩
          else
            if r < 1837 then
              if r < 1835 then
                if r < 1834 then
                  some ⟨"__DecodeA64_SVE", "decode_WHILELT_PN_RR__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_WHILELE_PN_RR__"⟩
              else
                if r < 1836 then
                  some ⟨"__DecodeA64_SVE", "decode_WHILEHI_PN_RR__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_WHILEHS_PN_RR__"⟩
            else
              if r < 1839 then
                if r < 1838 then
                  some ⟨"__DecodeA64_SVE", "decode_WHILEGT_PN_RR__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_WHILEGE_PN_RR__"⟩
              else
                if r < 1840 then
                  some ⟨"__DecodeA64_SVE", "decode_LD1B_Z_P_BZ_S_x32_unscaled"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LD1SB_Z_P_BZ_S_x32_unscaled"⟩
        else
          if r < 1849 then
            if r < 1845 then
              if r < 1843 then
                if r < 1842 then
                  some ⟨"__DecodeA64_SVE", "decode_LDFF1B_Z_P_BZ_S_x32_unscaled"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LDFF1SB_Z_P_BZ_S_x32_unscaled"⟩
              else
                if r < 1844 then
                  some ⟨"__DecodeA64_SVE", "decode_LD1H_Z_P_BZ_S_x32_unscaled"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LD1SH_Z_P_BZ_S_x32_unscaled"⟩
            else
              if r < 1847 then
                if r < 1846 then
                  some ⟨"__DecodeA64_SVE", "decode_LDFF1H_Z_P_BZ_S_x32_unscaled"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LDFF1SH_Z_P_BZ_S_x32_unscaled"⟩
              else
                if r < 1848 then
                  some ⟨"__DecodeA64_SVE", "decode_LD1W_Z_P_BZ_S_x32_unscaled"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LDFF1W_Z_P_BZ_S_x32_unscaled"⟩
          else
            if r < 1853 then
              if r < 1851 then
                if r < 1850 then
                  some ⟨"__DecodeA64_SVE", "decode_PRFB_I_P_BZ_S_x32_scaled"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_PRFH_I_P_BZ_S_x32_scaled"⟩
              else
                if r < 1852 then
                  some ⟨"__DecodeA64_SVE", "decode_PRFW_I_P_BZ_S_x32_scaled"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_PRFD_I_P_BZ_S_x32_scaled"⟩
            else
              if r < 1855 then
                if r < 1854 then
                  some ⟨"__DecodeA64_SVE", "decode_LD1H_Z_P_BZ_S_x32_scaled"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LD1SH_Z_P_BZ_S_x32_scaled"⟩
              else
                if r < 1856 then
                  some ⟨"__DecodeA64_SVE", "decode_LDFF1H_Z_P_BZ_S_x32_scaled"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LDFF1SH_Z_P_BZ_S_x32_scaled"⟩
    else
      if r < 1889 then
        if r < 1873 then
          if r < 1865 then
            if r < 1861 then
              if r < 1859 then
                if r < 1858 then
                  some ⟨"__DecodeA64_SVE", "decode_LD1W_Z_P_BZ_S_x32_scaled"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LDFF1W_Z_P_BZ_S_x32_scaled"⟩
              else
                if r < 1860 then
                  some ⟨"__DecodeA64_SVE", "decode_LDR_P_BI__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LDR_Z_BI__"⟩
            else
              if r < 1863 then
                if r < 1862 then
                  some ⟨"__DecodeA64_SVE", "decode_PRFB_I_P_BI_S"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_PRFH_I_P_BI_S"⟩
              else
                if r < 1864 then
                  some ⟨"__DecodeA64_SVE", "decode_PRFW_I_P_BI_S"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_PRFD_I_P_BI_S"⟩
          else
            if r < 1869 then
              if r < 1867 then
                if r < 1866 then
                  some ⟨"__DecodeA64_SVE", "decode_PRFB_I_P_BR_S"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_PRFH_I_P_BR_S"⟩
              else
                if r < 1868 then
                  some ⟨"__DecodeA64_SVE", "decode_PRFW_I_P_BR_S"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_PRFD_I_P_BR_S"⟩
            else
              if r < 1871 then
                if r < 1870 then
                  some ⟨"__DecodeA64_SVE", "decode_PRFB_I_P_AI_S"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_PRFH_I_P_AI_S"⟩
              else
                if r < 1872 then
                  some ⟨"__DecodeA64_SVE", "decode_PRFW_I_P_AI_S"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_PRFD_I_P_AI_S"⟩
        else
          if r < 1881 then
            if r < 1877 then
              if r < 1875 then
                if r < 1874 then
                  some ⟨"__DecodeA64_SVE", "decode_LD1B_Z_P_AI_S"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LD1SB_Z_P_AI_S"⟩
              else
                if r < 1876 then
                  some ⟨"__DecodeA64_SVE", "decode_LDFF1B_Z_P_AI_S"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LDFF1SB_Z_P_AI_S"⟩
            else
              if r < 1879 then
                if r < 1878 then
                  some ⟨"__DecodeA64_SVE", "decode_LD1H_Z_P_AI_S"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LD1SH_Z_P_AI_S"⟩
              else
                if r < 1880 then
                  some ⟨"__DecodeA64_SVE", "decode_LDFF1H_Z_P_AI_S"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LDFF1SH_Z_P_AI_S"⟩
          else
            if r < 1885 then
              if r < 1883 then
                if r < 1882 then
                  some ⟨"__DecodeA64_SVE", "decode_LD1W_Z_P_AI_S"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LDFF1W_Z_P_AI_S"⟩
              else
                if r < 1884 then
                  some ⟨"__DecodeA64_SVE", "decode_LD1RB_Z_P_BI_U8"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LD1RB_Z_P_BI_U16"⟩
            else
              if r < 1887 then
                if r < 1886 then
                  some ⟨"__DecodeA64_SVE", "decode_LD1RB_Z_P_BI_U32"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LD1RB_Z_P_BI_U64"⟩
              else
                if r < 1888 then
                  some ⟨"__DecodeA64_SVE", "decode_LD1RSW_Z_P_BI_S64"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LD1RH_Z_P_BI_U16"⟩
      else
        if r < 1905 then
          if r < 1897 then
            if r < 1893 then
              if r < 1891 then
                if r < 1890 then
                  some ⟨"__DecodeA64_SVE", "decode_LD1RH_Z_P_BI_U32"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LD1RH_Z_P_BI_U64"⟩
              else
                if r < 1892 then
                  some ⟨"__DecodeA64_SVE", "decode_LD1RSH_Z_P_BI_S64"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LD1RSH_Z_P_BI_S32"⟩
            else
              if r < 1895 then
                if r < 1894 then
                  some ⟨"__DecodeA64_SVE", "decode_LD1RW_Z_P_BI_U32"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LD1RW_Z_P_BI_U64"⟩
              else
                if r < 1896 then
                  some ⟨"__DecodeA64_SVE", "decode_LD1RSB_Z_P_BI_S64"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LD1RSB_Z_P_BI_S32"⟩
          else
            if r < 1901 then
              if r < 1899 then
                if r < 1898 then
                  some ⟨"__DecodeA64_SVE", "decode_LD1RSB_Z_P_BI_S16"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LD1RD_Z_P_BI_U64"⟩
              else
                if r < 1900 then
                  some ⟨"__DecodeA64_SVE", "decode_LD1B_Z_P_BR_U8"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LD1B_Z_P_BR_U16"⟩
            else
              if r < 1903 then
                if r < 1902 then
                  some ⟨"__DecodeA64_SVE", "decode_LD1B_Z_P_BR_U32"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LD1B_Z_P_BR_U64"⟩
              else
                if r < 1904 then
                  some ⟨"__DecodeA64_SVE", "decode_LD1SW_Z_P_BR_S64"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LD1H_Z_P_BR_U16"⟩
        else
          if r < 1913 then
            if r < 1909 then
              if r < 1907 then
                if r < 1906 then
                  some ⟨"__DecodeA64_SVE", "decode_LD1H_Z_P_BR_U32"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LD1H_Z_P_BR_U64"⟩
              else
                if r < 1908 then
                  some ⟨"__DecodeA64_SVE", "decode_LD1SH_Z_P_BR_S64"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LD1SH_Z_P_BR_S32"⟩
            else
              if r < 1911 then
                if r < 1910 then
                  some ⟨"__DecodeA64_SVE", "decode_LD1W_Z_P_BR_U32"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LD1W_Z_P_BR_U64"⟩
              else
                if r < 1912 then
                  some ⟨"__DecodeA64_SVE", "decode_LD1SB_Z_P_BR_S64"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LD1SB_Z_P_BR_S32"⟩
          else
            if r < 1917 then
              if r < 1915 then
                if r < 1914 then
                  some ⟨"__DecodeA64_SVE", "decode_LD1SB_Z_P_BR_S16"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LD1D_Z_P_BR_U64"⟩
              else
                if r < 1916 then
                  some ⟨"__DecodeA64_SVE", "decode_LD1W_Z_P_BR_U128"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LD1D_Z_P_BR_U128"⟩
            else
              if r < 1919 then
                if r < 1918 then
                  some ⟨"__DecodeA64_SVE", "decode_LDFF1B_Z_P_BR_U8"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LDFF1B_Z_P_BR_U16"⟩
              else
                if r < 1920 then
                  some ⟨"__DecodeA64_SVE", "decode_LDFF1B_Z_P_BR_U32"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LDFF1B_Z_P_BR_U64"⟩

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
