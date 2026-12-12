/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
namespace Bridge

def SourceNames.page2049 (r : Int) : Option (Key model) :=
  if r < 2049 || r > 2176 then none
  else
    if r < 2113 then
      if r < 2081 then
        if r < 2065 then
          if r < 2057 then
            if r < 2053 then
              if r < 2051 then
                if r < 2050 then
                  some ⟨"__DecodeA64_SVE", "decode_PRFB_I_P_AI_D"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_PRFH_I_P_AI_D"⟩
              else
                if r < 2052 then
                  some ⟨"__DecodeA64_SVE", "decode_PRFW_I_P_AI_D"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_PRFD_I_P_AI_D"⟩
            else
              if r < 2055 then
                if r < 2054 then
                  some ⟨"__DecodeA64_SVE", "decode_LD1B_Z_P_AI_D"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LD1SB_Z_P_AI_D"⟩
              else
                if r < 2056 then
                  some ⟨"__DecodeA64_SVE", "decode_LDFF1B_Z_P_AI_D"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LDFF1SB_Z_P_AI_D"⟩
          else
            if r < 2061 then
              if r < 2059 then
                if r < 2058 then
                  some ⟨"__DecodeA64_SVE", "decode_LD1H_Z_P_AI_D"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LD1SH_Z_P_AI_D"⟩
              else
                if r < 2060 then
                  some ⟨"__DecodeA64_SVE", "decode_LDFF1H_Z_P_AI_D"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LDFF1SH_Z_P_AI_D"⟩
            else
              if r < 2063 then
                if r < 2062 then
                  some ⟨"__DecodeA64_SVE", "decode_LD1W_Z_P_AI_D"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LD1SW_Z_P_AI_D"⟩
              else
                if r < 2064 then
                  some ⟨"__DecodeA64_SVE", "decode_LDFF1W_Z_P_AI_D"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LDFF1SW_Z_P_AI_D"⟩
        else
          if r < 2073 then
            if r < 2069 then
              if r < 2067 then
                if r < 2066 then
                  some ⟨"__DecodeA64_SVE", "decode_LD1D_Z_P_AI_D"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LDFF1D_Z_P_AI_D"⟩
              else
                if r < 2068 then
                  some ⟨"__DecodeA64_SVE", "decode_LD1B_Z_P_BZ_D_64_unscaled"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LD1SB_Z_P_BZ_D_64_unscaled"⟩
            else
              if r < 2071 then
                if r < 2070 then
                  some ⟨"__DecodeA64_SVE", "decode_LDFF1B_Z_P_BZ_D_64_unscaled"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LDFF1SB_Z_P_BZ_D_64_unscaled"⟩
              else
                if r < 2072 then
                  some ⟨"__DecodeA64_SVE", "decode_LD1H_Z_P_BZ_D_64_unscaled"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LD1SH_Z_P_BZ_D_64_unscaled"⟩
          else
            if r < 2077 then
              if r < 2075 then
                if r < 2074 then
                  some ⟨"__DecodeA64_SVE", "decode_LDFF1H_Z_P_BZ_D_64_unscaled"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LDFF1SH_Z_P_BZ_D_64_unscaled"⟩
              else
                if r < 2076 then
                  some ⟨"__DecodeA64_SVE", "decode_LD1W_Z_P_BZ_D_64_unscaled"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LD1SW_Z_P_BZ_D_64_unscaled"⟩
            else
              if r < 2079 then
                if r < 2078 then
                  some ⟨"__DecodeA64_SVE", "decode_LDFF1W_Z_P_BZ_D_64_unscaled"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LDFF1SW_Z_P_BZ_D_64_unscaled"⟩
              else
                if r < 2080 then
                  some ⟨"__DecodeA64_SVE", "decode_LD1D_Z_P_BZ_D_64_unscaled"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LDFF1D_Z_P_BZ_D_64_unscaled"⟩
      else
        if r < 2097 then
          if r < 2089 then
            if r < 2085 then
              if r < 2083 then
                if r < 2082 then
                  some ⟨"__DecodeA64_SVE", "decode_PRFB_I_P_BZ_D_64_scaled"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_PRFH_I_P_BZ_D_64_scaled"⟩
              else
                if r < 2084 then
                  some ⟨"__DecodeA64_SVE", "decode_PRFW_I_P_BZ_D_64_scaled"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_PRFD_I_P_BZ_D_64_scaled"⟩
            else
              if r < 2087 then
                if r < 2086 then
                  some ⟨"__DecodeA64_SVE", "decode_LD1H_Z_P_BZ_D_64_scaled"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LD1SH_Z_P_BZ_D_64_scaled"⟩
              else
                if r < 2088 then
                  some ⟨"__DecodeA64_SVE", "decode_LDFF1H_Z_P_BZ_D_64_scaled"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LDFF1SH_Z_P_BZ_D_64_scaled"⟩
          else
            if r < 2093 then
              if r < 2091 then
                if r < 2090 then
                  some ⟨"__DecodeA64_SVE", "decode_LD1W_Z_P_BZ_D_64_scaled"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LD1SW_Z_P_BZ_D_64_scaled"⟩
              else
                if r < 2092 then
                  some ⟨"__DecodeA64_SVE", "decode_LDFF1W_Z_P_BZ_D_64_scaled"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LDFF1SW_Z_P_BZ_D_64_scaled"⟩
            else
              if r < 2095 then
                if r < 2094 then
                  some ⟨"__DecodeA64_SVE", "decode_LD1D_Z_P_BZ_D_64_scaled"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LDFF1D_Z_P_BZ_D_64_scaled"⟩
              else
                if r < 2096 then
                  some ⟨"__DecodeA64_SVE", "decode_ST1B_Z_P_BR__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_ST1H_Z_P_BR__"⟩
        else
          if r < 2105 then
            if r < 2101 then
              if r < 2099 then
                if r < 2098 then
                  some ⟨"__DecodeA64_SVE", "decode_ST1W_Z_P_BR__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_ST1D_Z_P_BR__"⟩
              else
                if r < 2100 then
                  some ⟨"__DecodeA64_SVE", "decode_ST1W_Z_P_BR_U128"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_ST1D_Z_P_BR_U128"⟩
            else
              if r < 2103 then
                if r < 2102 then
                  some ⟨"__DecodeA64_SVE", "decode_STR_P_BI__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_STR_Z_BI__"⟩
              else
                if r < 2104 then
                  some ⟨"__DecodeA64_SVE", "decode_STNT1B_Z_P_BR_Contiguous"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_STNT1H_Z_P_BR_Contiguous"⟩
          else
            if r < 2109 then
              if r < 2107 then
                if r < 2106 then
                  some ⟨"__DecodeA64_SVE", "decode_STNT1W_Z_P_BR_Contiguous"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_STNT1D_Z_P_BR_Contiguous"⟩
              else
                if r < 2108 then
                  some ⟨"__DecodeA64_SVE", "decode_ST2B_Z_P_BR_Contiguous"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_ST2H_Z_P_BR_Contiguous"⟩
            else
              if r < 2111 then
                if r < 2110 then
                  some ⟨"__DecodeA64_SVE", "decode_ST2W_Z_P_BR_Contiguous"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_ST2D_Z_P_BR_Contiguous"⟩
              else
                if r < 2112 then
                  some ⟨"__DecodeA64_SVE", "decode_ST3B_Z_P_BR_Contiguous"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_ST3H_Z_P_BR_Contiguous"⟩
    else
      if r < 2145 then
        if r < 2129 then
          if r < 2121 then
            if r < 2117 then
              if r < 2115 then
                if r < 2114 then
                  some ⟨"__DecodeA64_SVE", "decode_ST3W_Z_P_BR_Contiguous"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_ST3D_Z_P_BR_Contiguous"⟩
              else
                if r < 2116 then
                  some ⟨"__DecodeA64_SVE", "decode_ST4B_Z_P_BR_Contiguous"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_ST4H_Z_P_BR_Contiguous"⟩
            else
              if r < 2119 then
                if r < 2118 then
                  some ⟨"__DecodeA64_SVE", "decode_ST4W_Z_P_BR_Contiguous"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_ST4D_Z_P_BR_Contiguous"⟩
              else
                if r < 2120 then
                  some ⟨"__DecodeA64_SVE", "decode_ST2Q_Z_P_BR_Contiguous"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_ST3Q_Z_P_BR_Contiguous"⟩
          else
            if r < 2125 then
              if r < 2123 then
                if r < 2122 then
                  some ⟨"__DecodeA64_SVE", "decode_ST4Q_Z_P_BR_Contiguous"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_ST1B_Z_P_BZ_D_x32_unscaled"⟩
              else
                if r < 2124 then
                  some ⟨"__DecodeA64_SVE", "decode_ST1H_Z_P_BZ_D_x32_unscaled"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_ST1W_Z_P_BZ_D_x32_unscaled"⟩
            else
              if r < 2127 then
                if r < 2126 then
                  some ⟨"__DecodeA64_SVE", "decode_ST1D_Z_P_BZ_D_x32_unscaled"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_ST1B_Z_P_BZ_S_x32_unscaled"⟩
              else
                if r < 2128 then
                  some ⟨"__DecodeA64_SVE", "decode_ST1H_Z_P_BZ_S_x32_unscaled"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_ST1W_Z_P_BZ_S_x32_unscaled"⟩
        else
          if r < 2137 then
            if r < 2133 then
              if r < 2131 then
                if r < 2130 then
                  some ⟨"__DecodeA64_SVE", "decode_ST1H_Z_P_BZ_D_x32_scaled"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_ST1W_Z_P_BZ_D_x32_scaled"⟩
              else
                if r < 2132 then
                  some ⟨"__DecodeA64_SVE", "decode_ST1D_Z_P_BZ_D_x32_scaled"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_ST1H_Z_P_BZ_S_x32_scaled"⟩
            else
              if r < 2135 then
                if r < 2134 then
                  some ⟨"__DecodeA64_SVE", "decode_ST1W_Z_P_BZ_S_x32_scaled"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_ST1B_Z_P_BZ_D_64_unscaled"⟩
              else
                if r < 2136 then
                  some ⟨"__DecodeA64_SVE", "decode_ST1H_Z_P_BZ_D_64_unscaled"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_ST1W_Z_P_BZ_D_64_unscaled"⟩
          else
            if r < 2141 then
              if r < 2139 then
                if r < 2138 then
                  some ⟨"__DecodeA64_SVE", "decode_ST1D_Z_P_BZ_D_64_unscaled"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_ST1H_Z_P_BZ_D_64_scaled"⟩
              else
                if r < 2140 then
                  some ⟨"__DecodeA64_SVE", "decode_ST1W_Z_P_BZ_D_64_scaled"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_ST1D_Z_P_BZ_D_64_scaled"⟩
            else
              if r < 2143 then
                if r < 2142 then
                  some ⟨"__DecodeA64_SVE", "decode_ST1B_Z_P_AI_D"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_ST1H_Z_P_AI_D"⟩
              else
                if r < 2144 then
                  some ⟨"__DecodeA64_SVE", "decode_ST1W_Z_P_AI_D"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_ST1D_Z_P_AI_D"⟩
      else
        if r < 2161 then
          if r < 2153 then
            if r < 2149 then
              if r < 2147 then
                if r < 2146 then
                  some ⟨"__DecodeA64_SVE", "decode_ST1B_Z_P_AI_S"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_ST1H_Z_P_AI_S"⟩
              else
                if r < 2148 then
                  some ⟨"__DecodeA64_SVE", "decode_ST1W_Z_P_AI_S"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_ST1B_Z_P_BI__"⟩
            else
              if r < 2151 then
                if r < 2150 then
                  some ⟨"__DecodeA64_SVE", "decode_ST1H_Z_P_BI__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_ST1W_Z_P_BI__"⟩
              else
                if r < 2152 then
                  some ⟨"__DecodeA64_SVE", "decode_ST1D_Z_P_BI__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_ST1W_Z_P_BI_U128"⟩
          else
            if r < 2157 then
              if r < 2155 then
                if r < 2154 then
                  some ⟨"__DecodeA64_SVE", "decode_ST1D_Z_P_BI_U128"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_STNT1B_Z_P_BI_Contiguous"⟩
              else
                if r < 2156 then
                  some ⟨"__DecodeA64_SVE", "decode_STNT1H_Z_P_BI_Contiguous"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_STNT1W_Z_P_BI_Contiguous"⟩
            else
              if r < 2159 then
                if r < 2158 then
                  some ⟨"__DecodeA64_SVE", "decode_STNT1D_Z_P_BI_Contiguous"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_ST2B_Z_P_BI_Contiguous"⟩
              else
                if r < 2160 then
                  some ⟨"__DecodeA64_SVE", "decode_ST2H_Z_P_BI_Contiguous"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_ST2W_Z_P_BI_Contiguous"⟩
        else
          if r < 2169 then
            if r < 2165 then
              if r < 2163 then
                if r < 2162 then
                  some ⟨"__DecodeA64_SVE", "decode_ST2D_Z_P_BI_Contiguous"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_ST3B_Z_P_BI_Contiguous"⟩
              else
                if r < 2164 then
                  some ⟨"__DecodeA64_SVE", "decode_ST3H_Z_P_BI_Contiguous"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_ST3W_Z_P_BI_Contiguous"⟩
            else
              if r < 2167 then
                if r < 2166 then
                  some ⟨"__DecodeA64_SVE", "decode_ST3D_Z_P_BI_Contiguous"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_ST4B_Z_P_BI_Contiguous"⟩
              else
                if r < 2168 then
                  some ⟨"__DecodeA64_SVE", "decode_ST4H_Z_P_BI_Contiguous"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_ST4W_Z_P_BI_Contiguous"⟩
          else
            if r < 2173 then
              if r < 2171 then
                if r < 2170 then
                  some ⟨"__DecodeA64_SVE", "decode_ST4D_Z_P_BI_Contiguous"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_ST2Q_Z_P_BI_Contiguous"⟩
              else
                if r < 2172 then
                  some ⟨"__DecodeA64_SVE", "decode_ST3Q_Z_P_BI_Contiguous"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_ST4Q_Z_P_BI_Contiguous"⟩
            else
              if r < 2175 then
                if r < 2174 then
                  some ⟨"__DecodeA64_SVE", "decode_LDNT1B_Z_P_AR_S_x32_unscaled"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LDNT1H_Z_P_AR_S_x32_unscaled"⟩
              else
                if r < 2176 then
                  some ⟨"__DecodeA64_SVE", "decode_LDNT1W_Z_P_AR_S_x32_unscaled"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LDNT1SB_Z_P_AR_S_x32_unscaled"⟩

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
