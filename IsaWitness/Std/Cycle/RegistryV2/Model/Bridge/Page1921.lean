/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
namespace Bridge

def SourceNames.page1921 (r : Int) : Option (Key model) :=
  if r < 1921 || r > 2048 then none
  else
    if r < 1985 then
      if r < 1953 then
        if r < 1937 then
          if r < 1929 then
            if r < 1925 then
              if r < 1923 then
                if r < 1922 then
                  some ⟨"__DecodeA64_SVE", "decode_LDFF1SW_Z_P_BR_S64"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LDFF1H_Z_P_BR_U16"⟩
              else
                if r < 1924 then
                  some ⟨"__DecodeA64_SVE", "decode_LDFF1H_Z_P_BR_U32"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LDFF1H_Z_P_BR_U64"⟩
            else
              if r < 1927 then
                if r < 1926 then
                  some ⟨"__DecodeA64_SVE", "decode_LDFF1SH_Z_P_BR_S64"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LDFF1SH_Z_P_BR_S32"⟩
              else
                if r < 1928 then
                  some ⟨"__DecodeA64_SVE", "decode_LDFF1W_Z_P_BR_U32"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LDFF1W_Z_P_BR_U64"⟩
          else
            if r < 1933 then
              if r < 1931 then
                if r < 1930 then
                  some ⟨"__DecodeA64_SVE", "decode_LDFF1SB_Z_P_BR_S64"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LDFF1SB_Z_P_BR_S32"⟩
              else
                if r < 1932 then
                  some ⟨"__DecodeA64_SVE", "decode_LDFF1SB_Z_P_BR_S16"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LDFF1D_Z_P_BR_U64"⟩
            else
              if r < 1935 then
                if r < 1934 then
                  some ⟨"__DecodeA64_SVE", "decode_LDNT1B_Z_P_BR_Contiguous"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LDNT1H_Z_P_BR_Contiguous"⟩
              else
                if r < 1936 then
                  some ⟨"__DecodeA64_SVE", "decode_LDNT1W_Z_P_BR_Contiguous"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LDNT1D_Z_P_BR_Contiguous"⟩
        else
          if r < 1945 then
            if r < 1941 then
              if r < 1939 then
                if r < 1938 then
                  some ⟨"__DecodeA64_SVE", "decode_LD2B_Z_P_BR_Contiguous"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LD2H_Z_P_BR_Contiguous"⟩
              else
                if r < 1940 then
                  some ⟨"__DecodeA64_SVE", "decode_LD2W_Z_P_BR_Contiguous"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LD2D_Z_P_BR_Contiguous"⟩
            else
              if r < 1943 then
                if r < 1942 then
                  some ⟨"__DecodeA64_SVE", "decode_LD3B_Z_P_BR_Contiguous"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LD3H_Z_P_BR_Contiguous"⟩
              else
                if r < 1944 then
                  some ⟨"__DecodeA64_SVE", "decode_LD3W_Z_P_BR_Contiguous"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LD3D_Z_P_BR_Contiguous"⟩
          else
            if r < 1949 then
              if r < 1947 then
                if r < 1946 then
                  some ⟨"__DecodeA64_SVE", "decode_LD4B_Z_P_BR_Contiguous"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LD4H_Z_P_BR_Contiguous"⟩
              else
                if r < 1948 then
                  some ⟨"__DecodeA64_SVE", "decode_LD4W_Z_P_BR_Contiguous"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LD4D_Z_P_BR_Contiguous"⟩
            else
              if r < 1951 then
                if r < 1950 then
                  some ⟨"__DecodeA64_SVE", "decode_LD2Q_Z_P_BR_Contiguous"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LD3Q_Z_P_BR_Contiguous"⟩
              else
                if r < 1952 then
                  some ⟨"__DecodeA64_SVE", "decode_LD4Q_Z_P_BR_Contiguous"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LD1RQB_Z_P_BR_Contiguous"⟩
      else
        if r < 1969 then
          if r < 1961 then
            if r < 1957 then
              if r < 1955 then
                if r < 1954 then
                  some ⟨"__DecodeA64_SVE", "decode_LD1RQH_Z_P_BR_Contiguous"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LD1RQW_Z_P_BR_Contiguous"⟩
              else
                if r < 1956 then
                  some ⟨"__DecodeA64_SVE", "decode_LD1RQD_Z_P_BR_Contiguous"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LD1ROB_Z_P_BR_Contiguous"⟩
            else
              if r < 1959 then
                if r < 1958 then
                  some ⟨"__DecodeA64_SVE", "decode_LD1ROH_Z_P_BR_Contiguous"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LD1ROW_Z_P_BR_Contiguous"⟩
              else
                if r < 1960 then
                  some ⟨"__DecodeA64_SVE", "decode_LD1ROD_Z_P_BR_Contiguous"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LD1B_Z_P_BI_U8"⟩
          else
            if r < 1965 then
              if r < 1963 then
                if r < 1962 then
                  some ⟨"__DecodeA64_SVE", "decode_LD1B_Z_P_BI_U16"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LD1B_Z_P_BI_U32"⟩
              else
                if r < 1964 then
                  some ⟨"__DecodeA64_SVE", "decode_LD1B_Z_P_BI_U64"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LD1SW_Z_P_BI_S64"⟩
            else
              if r < 1967 then
                if r < 1966 then
                  some ⟨"__DecodeA64_SVE", "decode_LD1H_Z_P_BI_U16"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LD1H_Z_P_BI_U32"⟩
              else
                if r < 1968 then
                  some ⟨"__DecodeA64_SVE", "decode_LD1H_Z_P_BI_U64"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LD1SH_Z_P_BI_S64"⟩
        else
          if r < 1977 then
            if r < 1973 then
              if r < 1971 then
                if r < 1970 then
                  some ⟨"__DecodeA64_SVE", "decode_LD1SH_Z_P_BI_S32"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LD1W_Z_P_BI_U32"⟩
              else
                if r < 1972 then
                  some ⟨"__DecodeA64_SVE", "decode_LD1W_Z_P_BI_U64"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LD1SB_Z_P_BI_S64"⟩
            else
              if r < 1975 then
                if r < 1974 then
                  some ⟨"__DecodeA64_SVE", "decode_LD1SB_Z_P_BI_S32"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LD1SB_Z_P_BI_S16"⟩
              else
                if r < 1976 then
                  some ⟨"__DecodeA64_SVE", "decode_LD1D_Z_P_BI_U64"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LDNF1B_Z_P_BI_U8"⟩
          else
            if r < 1981 then
              if r < 1979 then
                if r < 1978 then
                  some ⟨"__DecodeA64_SVE", "decode_LDNF1B_Z_P_BI_U16"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LDNF1B_Z_P_BI_U32"⟩
              else
                if r < 1980 then
                  some ⟨"__DecodeA64_SVE", "decode_LDNF1B_Z_P_BI_U64"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LDNF1SW_Z_P_BI_S64"⟩
            else
              if r < 1983 then
                if r < 1982 then
                  some ⟨"__DecodeA64_SVE", "decode_LDNF1H_Z_P_BI_U16"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LDNF1H_Z_P_BI_U32"⟩
              else
                if r < 1984 then
                  some ⟨"__DecodeA64_SVE", "decode_LDNF1H_Z_P_BI_U64"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LDNF1SH_Z_P_BI_S64"⟩
    else
      if r < 2017 then
        if r < 2001 then
          if r < 1993 then
            if r < 1989 then
              if r < 1987 then
                if r < 1986 then
                  some ⟨"__DecodeA64_SVE", "decode_LDNF1SH_Z_P_BI_S32"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LDNF1W_Z_P_BI_U32"⟩
              else
                if r < 1988 then
                  some ⟨"__DecodeA64_SVE", "decode_LDNF1W_Z_P_BI_U64"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LDNF1SB_Z_P_BI_S64"⟩
            else
              if r < 1991 then
                if r < 1990 then
                  some ⟨"__DecodeA64_SVE", "decode_LDNF1SB_Z_P_BI_S32"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LDNF1SB_Z_P_BI_S16"⟩
              else
                if r < 1992 then
                  some ⟨"__DecodeA64_SVE", "decode_LDNF1D_Z_P_BI_U64"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LD1W_Z_P_BI_U128"⟩
          else
            if r < 1997 then
              if r < 1995 then
                if r < 1994 then
                  some ⟨"__DecodeA64_SVE", "decode_LD1D_Z_P_BI_U128"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LDNT1B_Z_P_BI_Contiguous"⟩
              else
                if r < 1996 then
                  some ⟨"__DecodeA64_SVE", "decode_LDNT1H_Z_P_BI_Contiguous"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LDNT1W_Z_P_BI_Contiguous"⟩
            else
              if r < 1999 then
                if r < 1998 then
                  some ⟨"__DecodeA64_SVE", "decode_LDNT1D_Z_P_BI_Contiguous"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LD2B_Z_P_BI_Contiguous"⟩
              else
                if r < 2000 then
                  some ⟨"__DecodeA64_SVE", "decode_LD2H_Z_P_BI_Contiguous"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LD2W_Z_P_BI_Contiguous"⟩
        else
          if r < 2009 then
            if r < 2005 then
              if r < 2003 then
                if r < 2002 then
                  some ⟨"__DecodeA64_SVE", "decode_LD2D_Z_P_BI_Contiguous"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LD3B_Z_P_BI_Contiguous"⟩
              else
                if r < 2004 then
                  some ⟨"__DecodeA64_SVE", "decode_LD3H_Z_P_BI_Contiguous"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LD3W_Z_P_BI_Contiguous"⟩
            else
              if r < 2007 then
                if r < 2006 then
                  some ⟨"__DecodeA64_SVE", "decode_LD3D_Z_P_BI_Contiguous"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LD4B_Z_P_BI_Contiguous"⟩
              else
                if r < 2008 then
                  some ⟨"__DecodeA64_SVE", "decode_LD4H_Z_P_BI_Contiguous"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LD4W_Z_P_BI_Contiguous"⟩
          else
            if r < 2013 then
              if r < 2011 then
                if r < 2010 then
                  some ⟨"__DecodeA64_SVE", "decode_LD4D_Z_P_BI_Contiguous"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LD2Q_Z_P_BI_Contiguous"⟩
              else
                if r < 2012 then
                  some ⟨"__DecodeA64_SVE", "decode_LD3Q_Z_P_BI_Contiguous"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LD4Q_Z_P_BI_Contiguous"⟩
            else
              if r < 2015 then
                if r < 2014 then
                  some ⟨"__DecodeA64_SVE", "decode_LD1RQB_Z_P_BI_U8"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LD1RQH_Z_P_BI_U16"⟩
              else
                if r < 2016 then
                  some ⟨"__DecodeA64_SVE", "decode_LD1RQW_Z_P_BI_U32"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LD1RQD_Z_P_BI_U64"⟩
      else
        if r < 2033 then
          if r < 2025 then
            if r < 2021 then
              if r < 2019 then
                if r < 2018 then
                  some ⟨"__DecodeA64_SVE", "decode_LD1ROB_Z_P_BI_U8"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LD1ROH_Z_P_BI_U16"⟩
              else
                if r < 2020 then
                  some ⟨"__DecodeA64_SVE", "decode_LD1ROW_Z_P_BI_U32"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LD1ROD_Z_P_BI_U64"⟩
            else
              if r < 2023 then
                if r < 2022 then
                  some ⟨"__DecodeA64_SVE", "decode_LD1B_Z_P_BZ_D_x32_unscaled"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LD1SB_Z_P_BZ_D_x32_unscaled"⟩
              else
                if r < 2024 then
                  some ⟨"__DecodeA64_SVE", "decode_LDFF1B_Z_P_BZ_D_x32_unscaled"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LDFF1SB_Z_P_BZ_D_x32_unscaled"⟩
          else
            if r < 2029 then
              if r < 2027 then
                if r < 2026 then
                  some ⟨"__DecodeA64_SVE", "decode_LD1H_Z_P_BZ_D_x32_unscaled"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LD1SH_Z_P_BZ_D_x32_unscaled"⟩
              else
                if r < 2028 then
                  some ⟨"__DecodeA64_SVE", "decode_LDFF1H_Z_P_BZ_D_x32_unscaled"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LDFF1SH_Z_P_BZ_D_x32_unscaled"⟩
            else
              if r < 2031 then
                if r < 2030 then
                  some ⟨"__DecodeA64_SVE", "decode_LD1W_Z_P_BZ_D_x32_unscaled"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LD1SW_Z_P_BZ_D_x32_unscaled"⟩
              else
                if r < 2032 then
                  some ⟨"__DecodeA64_SVE", "decode_LDFF1W_Z_P_BZ_D_x32_unscaled"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LDFF1SW_Z_P_BZ_D_x32_unscaled"⟩
        else
          if r < 2041 then
            if r < 2037 then
              if r < 2035 then
                if r < 2034 then
                  some ⟨"__DecodeA64_SVE", "decode_LD1D_Z_P_BZ_D_x32_unscaled"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LDFF1D_Z_P_BZ_D_x32_unscaled"⟩
              else
                if r < 2036 then
                  some ⟨"__DecodeA64_SVE", "decode_PRFB_I_P_BZ_D_x32_scaled"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_PRFH_I_P_BZ_D_x32_scaled"⟩
            else
              if r < 2039 then
                if r < 2038 then
                  some ⟨"__DecodeA64_SVE", "decode_PRFW_I_P_BZ_D_x32_scaled"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_PRFD_I_P_BZ_D_x32_scaled"⟩
              else
                if r < 2040 then
                  some ⟨"__DecodeA64_SVE", "decode_LD1H_Z_P_BZ_D_x32_scaled"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LD1SH_Z_P_BZ_D_x32_scaled"⟩
          else
            if r < 2045 then
              if r < 2043 then
                if r < 2042 then
                  some ⟨"__DecodeA64_SVE", "decode_LDFF1H_Z_P_BZ_D_x32_scaled"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LDFF1SH_Z_P_BZ_D_x32_scaled"⟩
              else
                if r < 2044 then
                  some ⟨"__DecodeA64_SVE", "decode_LD1W_Z_P_BZ_D_x32_scaled"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LD1SW_Z_P_BZ_D_x32_scaled"⟩
            else
              if r < 2047 then
                if r < 2046 then
                  some ⟨"__DecodeA64_SVE", "decode_LDFF1W_Z_P_BZ_D_x32_scaled"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LDFF1SW_Z_P_BZ_D_x32_scaled"⟩
              else
                if r < 2048 then
                  some ⟨"__DecodeA64_SVE", "decode_LD1D_Z_P_BZ_D_x32_scaled"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LDFF1D_Z_P_BZ_D_x32_scaled"⟩

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
