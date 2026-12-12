/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
namespace Bridge

def SourceNames.page2177 (r : Int) : Option (Key model) :=
  if r < 2177 || r > 2304 then none
  else
    if r < 2241 then
      if r < 2209 then
        if r < 2193 then
          if r < 2185 then
            if r < 2181 then
              if r < 2179 then
                if r < 2178 then
                  some ⟨"__DecodeA64_SVE", "decode_LDNT1SH_Z_P_AR_S_x32_unscaled"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LDNT1B_Z_P_AR_D_64_unscaled"⟩
              else
                if r < 2180 then
                  some ⟨"__DecodeA64_SVE", "decode_LDNT1H_Z_P_AR_D_64_unscaled"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LDNT1W_Z_P_AR_D_64_unscaled"⟩
            else
              if r < 2183 then
                if r < 2182 then
                  some ⟨"__DecodeA64_SVE", "decode_LDNT1D_Z_P_AR_D_64_unscaled"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LDNT1SB_Z_P_AR_D_64_unscaled"⟩
              else
                if r < 2184 then
                  some ⟨"__DecodeA64_SVE", "decode_LDNT1SH_Z_P_AR_D_64_unscaled"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LDNT1SW_Z_P_AR_D_64_unscaled"⟩
          else
            if r < 2189 then
              if r < 2187 then
                if r < 2186 then
                  some ⟨"__DecodeA64_SVE", "decode_STNT1B_Z_P_AR_S_x32_unscaled"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_STNT1H_Z_P_AR_S_x32_unscaled"⟩
              else
                if r < 2188 then
                  some ⟨"__DecodeA64_SVE", "decode_STNT1W_Z_P_AR_S_x32_unscaled"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_STNT1B_Z_P_AR_D_64_unscaled"⟩
            else
              if r < 2191 then
                if r < 2190 then
                  some ⟨"__DecodeA64_SVE", "decode_STNT1H_Z_P_AR_D_64_unscaled"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_STNT1W_Z_P_AR_D_64_unscaled"⟩
              else
                if r < 2192 then
                  some ⟨"__DecodeA64_SVE", "decode_STNT1D_Z_P_AR_D_64_unscaled"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_LD1Q_Z_P_AR_D_64_unscaled"⟩
        else
          if r < 2201 then
            if r < 2197 then
              if r < 2195 then
                if r < 2194 then
                  some ⟨"__DecodeA64_SVE", "decode_ST1Q_Z_P_AR_D_64_unscaled"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_LD1B_MZ_P_BR_2"⟩
              else
                if r < 2196 then
                  some ⟨"__DecodeA64_SME", "decode_LD1H_MZ_P_BR_2"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_LD1W_MZ_P_BR_2"⟩
            else
              if r < 2199 then
                if r < 2198 then
                  some ⟨"__DecodeA64_SME", "decode_LD1D_MZ_P_BR_2"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_LD1B_MZ_P_BR_4"⟩
              else
                if r < 2200 then
                  some ⟨"__DecodeA64_SME", "decode_LD1H_MZ_P_BR_4"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_LD1W_MZ_P_BR_4"⟩
          else
            if r < 2205 then
              if r < 2203 then
                if r < 2202 then
                  some ⟨"__DecodeA64_SME", "decode_LD1D_MZ_P_BR_4"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_LDNT1B_MZ_P_BR_2"⟩
              else
                if r < 2204 then
                  some ⟨"__DecodeA64_SME", "decode_LDNT1H_MZ_P_BR_2"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_LDNT1W_MZ_P_BR_2"⟩
            else
              if r < 2207 then
                if r < 2206 then
                  some ⟨"__DecodeA64_SME", "decode_LDNT1D_MZ_P_BR_2"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_LDNT1B_MZ_P_BR_4"⟩
              else
                if r < 2208 then
                  some ⟨"__DecodeA64_SME", "decode_LDNT1H_MZ_P_BR_4"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_LDNT1W_MZ_P_BR_4"⟩
      else
        if r < 2225 then
          if r < 2217 then
            if r < 2213 then
              if r < 2211 then
                if r < 2210 then
                  some ⟨"__DecodeA64_SME", "decode_LDNT1D_MZ_P_BR_4"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_ST1B_MZ_P_BR_2"⟩
              else
                if r < 2212 then
                  some ⟨"__DecodeA64_SME", "decode_ST1H_MZ_P_BR_2"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_ST1W_MZ_P_BR_2"⟩
            else
              if r < 2215 then
                if r < 2214 then
                  some ⟨"__DecodeA64_SME", "decode_ST1D_MZ_P_BR_2"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_ST1B_MZ_P_BR_4"⟩
              else
                if r < 2216 then
                  some ⟨"__DecodeA64_SME", "decode_ST1H_MZ_P_BR_4"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_ST1W_MZ_P_BR_4"⟩
          else
            if r < 2221 then
              if r < 2219 then
                if r < 2218 then
                  some ⟨"__DecodeA64_SME", "decode_ST1D_MZ_P_BR_4"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_STNT1B_MZ_P_BR_2"⟩
              else
                if r < 2220 then
                  some ⟨"__DecodeA64_SME", "decode_STNT1H_MZ_P_BR_2"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_STNT1W_MZ_P_BR_2"⟩
            else
              if r < 2223 then
                if r < 2222 then
                  some ⟨"__DecodeA64_SME", "decode_STNT1D_MZ_P_BR_2"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_STNT1B_MZ_P_BR_4"⟩
              else
                if r < 2224 then
                  some ⟨"__DecodeA64_SME", "decode_STNT1H_MZ_P_BR_4"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_STNT1W_MZ_P_BR_4"⟩
        else
          if r < 2233 then
            if r < 2229 then
              if r < 2227 then
                if r < 2226 then
                  some ⟨"__DecodeA64_SME", "decode_STNT1D_MZ_P_BR_4"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_LD1B_MZ_P_BI_2"⟩
              else
                if r < 2228 then
                  some ⟨"__DecodeA64_SME", "decode_LD1H_MZ_P_BI_2"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_LD1W_MZ_P_BI_2"⟩
            else
              if r < 2231 then
                if r < 2230 then
                  some ⟨"__DecodeA64_SME", "decode_LD1D_MZ_P_BI_2"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_LD1B_MZ_P_BI_4"⟩
              else
                if r < 2232 then
                  some ⟨"__DecodeA64_SME", "decode_LD1H_MZ_P_BI_4"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_LD1W_MZ_P_BI_4"⟩
          else
            if r < 2237 then
              if r < 2235 then
                if r < 2234 then
                  some ⟨"__DecodeA64_SME", "decode_LD1D_MZ_P_BI_4"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_LDNT1B_MZ_P_BI_2"⟩
              else
                if r < 2236 then
                  some ⟨"__DecodeA64_SME", "decode_LDNT1H_MZ_P_BI_2"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_LDNT1W_MZ_P_BI_2"⟩
            else
              if r < 2239 then
                if r < 2238 then
                  some ⟨"__DecodeA64_SME", "decode_LDNT1D_MZ_P_BI_2"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_LDNT1B_MZ_P_BI_4"⟩
              else
                if r < 2240 then
                  some ⟨"__DecodeA64_SME", "decode_LDNT1H_MZ_P_BI_4"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_LDNT1W_MZ_P_BI_4"⟩
    else
      if r < 2273 then
        if r < 2257 then
          if r < 2249 then
            if r < 2245 then
              if r < 2243 then
                if r < 2242 then
                  some ⟨"__DecodeA64_SME", "decode_LDNT1D_MZ_P_BI_4"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_ST1B_MZ_P_BI_2"⟩
              else
                if r < 2244 then
                  some ⟨"__DecodeA64_SME", "decode_ST1H_MZ_P_BI_2"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_ST1W_MZ_P_BI_2"⟩
            else
              if r < 2247 then
                if r < 2246 then
                  some ⟨"__DecodeA64_SME", "decode_ST1D_MZ_P_BI_2"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_ST1B_MZ_P_BI_4"⟩
              else
                if r < 2248 then
                  some ⟨"__DecodeA64_SME", "decode_ST1H_MZ_P_BI_4"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_ST1W_MZ_P_BI_4"⟩
          else
            if r < 2253 then
              if r < 2251 then
                if r < 2250 then
                  some ⟨"__DecodeA64_SME", "decode_ST1D_MZ_P_BI_4"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_STNT1B_MZ_P_BI_2"⟩
              else
                if r < 2252 then
                  some ⟨"__DecodeA64_SME", "decode_STNT1H_MZ_P_BI_2"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_STNT1W_MZ_P_BI_2"⟩
            else
              if r < 2255 then
                if r < 2254 then
                  some ⟨"__DecodeA64_SME", "decode_STNT1D_MZ_P_BI_2"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_STNT1B_MZ_P_BI_4"⟩
              else
                if r < 2256 then
                  some ⟨"__DecodeA64_SME", "decode_STNT1H_MZ_P_BI_4"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_STNT1W_MZ_P_BI_4"⟩
        else
          if r < 2265 then
            if r < 2261 then
              if r < 2259 then
                if r < 2258 then
                  some ⟨"__DecodeA64_SME", "decode_STNT1D_MZ_P_BI_4"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_FMOPA_ZA_PP_ZZ_32"⟩
              else
                if r < 2260 then
                  some ⟨"__DecodeA64_SME", "decode_FMOPS_ZA_PP_ZZ_32"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_FMOPA_ZA_PP_ZZ_64"⟩
            else
              if r < 2263 then
                if r < 2262 then
                  some ⟨"__DecodeA64_SME", "decode_FMOPS_ZA_PP_ZZ_64"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_BFMOPA_ZA32_PP_ZZ__"⟩
              else
                if r < 2264 then
                  some ⟨"__DecodeA64_SME", "decode_BFMOPS_ZA32_PP_ZZ__"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_FMOPA_ZA32_PP_ZZ_16"⟩
          else
            if r < 2269 then
              if r < 2267 then
                if r < 2266 then
                  some ⟨"__DecodeA64_SME", "decode_FMOPS_ZA32_PP_ZZ_16"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_SMOPA_ZA_PP_ZZ_32"⟩
              else
                if r < 2268 then
                  some ⟨"__DecodeA64_SME", "decode_SUMOPA_ZA_PP_ZZ_32"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_USMOPA_ZA_PP_ZZ_32"⟩
            else
              if r < 2271 then
                if r < 2270 then
                  some ⟨"__DecodeA64_SME", "decode_UMOPA_ZA_PP_ZZ_32"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_SMOPS_ZA_PP_ZZ_32"⟩
              else
                if r < 2272 then
                  some ⟨"__DecodeA64_SME", "decode_SUMOPS_ZA_PP_ZZ_32"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_USMOPS_ZA_PP_ZZ_32"⟩
      else
        if r < 2289 then
          if r < 2281 then
            if r < 2277 then
              if r < 2275 then
                if r < 2274 then
                  some ⟨"__DecodeA64_SME", "decode_UMOPS_ZA_PP_ZZ_32"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_SMOPA_ZA_PP_ZZ_64"⟩
              else
                if r < 2276 then
                  some ⟨"__DecodeA64_SME", "decode_SUMOPA_ZA_PP_ZZ_64"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_USMOPA_ZA_PP_ZZ_64"⟩
            else
              if r < 2279 then
                if r < 2278 then
                  some ⟨"__DecodeA64_SME", "decode_UMOPA_ZA_PP_ZZ_64"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_SMOPS_ZA_PP_ZZ_64"⟩
              else
                if r < 2280 then
                  some ⟨"__DecodeA64_SME", "decode_SUMOPS_ZA_PP_ZZ_64"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_USMOPS_ZA_PP_ZZ_64"⟩
          else
            if r < 2285 then
              if r < 2283 then
                if r < 2282 then
                  some ⟨"__DecodeA64_SME", "decode_UMOPS_ZA_PP_ZZ_64"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_MOVA_ZA_P_RZ_B"⟩
              else
                if r < 2284 then
                  some ⟨"__DecodeA64_SME", "decode_MOVA_ZA_P_RZ_H"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_MOVA_ZA_P_RZ_W"⟩
            else
              if r < 2287 then
                if r < 2286 then
                  some ⟨"__DecodeA64_SME", "decode_MOVA_ZA_P_RZ_D"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_MOVA_ZA_P_RZ_Q"⟩
              else
                if r < 2288 then
                  some ⟨"__DecodeA64_SME", "decode_MOVA_Z_P_RZA_B"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_MOVA_Z_P_RZA_H"⟩
        else
          if r < 2297 then
            if r < 2293 then
              if r < 2291 then
                if r < 2290 then
                  some ⟨"__DecodeA64_SME", "decode_MOVA_Z_P_RZA_W"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_MOVA_Z_P_RZA_D"⟩
              else
                if r < 2292 then
                  some ⟨"__DecodeA64_SME", "decode_MOVA_Z_P_RZA_Q"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_LDR_ZA_RI__"⟩
            else
              if r < 2295 then
                if r < 2294 then
                  some ⟨"__DecodeA64_SME", "decode_STR_ZA_RI__"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_LD1B_ZA_P_RRR__"⟩
              else
                if r < 2296 then
                  some ⟨"__DecodeA64_SME", "decode_LD1H_ZA_P_RRR__"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_LD1W_ZA_P_RRR__"⟩
          else
            if r < 2301 then
              if r < 2299 then
                if r < 2298 then
                  some ⟨"__DecodeA64_SME", "decode_LD1D_ZA_P_RRR__"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_LD1Q_ZA_P_RRR__"⟩
              else
                if r < 2300 then
                  some ⟨"__DecodeA64_SME", "decode_ST1B_ZA_P_RRR__"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_ST1H_ZA_P_RRR__"⟩
            else
              if r < 2303 then
                if r < 2302 then
                  some ⟨"__DecodeA64_SME", "decode_ST1W_ZA_P_RRR__"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_ST1D_ZA_P_RRR__"⟩
              else
                if r < 2304 then
                  some ⟨"__DecodeA64_SME", "decode_ST1Q_ZA_P_RRR__"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_ADDHA_ZA_PP_Z_32"⟩

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
