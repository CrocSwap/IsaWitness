/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
namespace Bridge

def SourceNames.page2305 (r : Int) : Option (Key model) :=
  if r < 2305 || r > 2432 then none
  else
    if r < 2369 then
      if r < 2337 then
        if r < 2321 then
          if r < 2313 then
            if r < 2309 then
              if r < 2307 then
                if r < 2306 then
                  some ⟨"__DecodeA64_SME", "decode_ADDHA_ZA_PP_Z_64"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_ADDVA_ZA_PP_Z_32"⟩
              else
                if r < 2308 then
                  some ⟨"__DecodeA64_SME", "decode_ADDVA_ZA_PP_Z_64"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_ZERO_ZA_I__"⟩
            else
              if r < 2311 then
                if r < 2310 then
                  some ⟨"__DecodeA64_SME", "decode_MOVA_ZA2_Z_B1"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_MOVA_ZA2_Z_H1"⟩
              else
                if r < 2312 then
                  some ⟨"__DecodeA64_SME", "decode_MOVA_ZA2_Z_W1"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_MOVA_ZA2_Z_D1"⟩
          else
            if r < 2317 then
              if r < 2315 then
                if r < 2314 then
                  some ⟨"__DecodeA64_SME", "decode_MOVA_ZA4_Z_B1"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_MOVA_ZA4_Z_H1"⟩
              else
                if r < 2316 then
                  some ⟨"__DecodeA64_SME", "decode_MOVA_ZA4_Z_W1"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_MOVA_ZA4_Z_D1"⟩
            else
              if r < 2319 then
                if r < 2318 then
                  some ⟨"__DecodeA64_SME", "decode_MOVA_ZA_MZ2_1"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_MOVA_ZA_MZ4_1"⟩
              else
                if r < 2320 then
                  some ⟨"__DecodeA64_SME", "decode_MOVA_MZ2_ZA_B1"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_MOVA_MZ2_ZA_H1"⟩
        else
          if r < 2329 then
            if r < 2325 then
              if r < 2323 then
                if r < 2322 then
                  some ⟨"__DecodeA64_SME", "decode_MOVA_MZ2_ZA_W1"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_MOVA_MZ2_ZA_D1"⟩
              else
                if r < 2324 then
                  some ⟨"__DecodeA64_SME", "decode_MOVA_MZ4_ZA_B1"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_MOVA_MZ4_ZA_H1"⟩
            else
              if r < 2327 then
                if r < 2326 then
                  some ⟨"__DecodeA64_SME", "decode_MOVA_MZ4_ZA_W1"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_MOVA_MZ4_ZA_D1"⟩
              else
                if r < 2328 then
                  some ⟨"__DecodeA64_SME", "decode_MOVA_MZ_ZA2_1"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_MOVA_MZ_ZA4_1"⟩
          else
            if r < 2333 then
              if r < 2331 then
                if r < 2330 then
                  some ⟨"__DecodeA64_SME", "decode_LD1B_MZx_P_BR_2x8"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_LD1H_MZx_P_BR_2x8"⟩
              else
                if r < 2332 then
                  some ⟨"__DecodeA64_SME", "decode_LD1W_MZx_P_BR_2x8"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_LD1D_MZx_P_BR_2x8"⟩
            else
              if r < 2335 then
                if r < 2334 then
                  some ⟨"__DecodeA64_SME", "decode_LD1B_MZx_P_BR_4x4"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_LD1H_MZx_P_BR_4x4"⟩
              else
                if r < 2336 then
                  some ⟨"__DecodeA64_SME", "decode_LD1W_MZx_P_BR_4x4"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_LD1D_MZx_P_BR_4x4"⟩
      else
        if r < 2353 then
          if r < 2345 then
            if r < 2341 then
              if r < 2339 then
                if r < 2338 then
                  some ⟨"__DecodeA64_SME", "decode_LDNT1B_MZx_P_BR_2x8"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_LDNT1H_MZx_P_BR_2x8"⟩
              else
                if r < 2340 then
                  some ⟨"__DecodeA64_SME", "decode_LDNT1W_MZx_P_BR_2x8"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_LDNT1D_MZx_P_BR_2x8"⟩
            else
              if r < 2343 then
                if r < 2342 then
                  some ⟨"__DecodeA64_SME", "decode_LDNT1B_MZx_P_BR_4x4"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_LDNT1H_MZx_P_BR_4x4"⟩
              else
                if r < 2344 then
                  some ⟨"__DecodeA64_SME", "decode_LDNT1W_MZx_P_BR_4x4"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_LDNT1D_MZx_P_BR_4x4"⟩
          else
            if r < 2349 then
              if r < 2347 then
                if r < 2346 then
                  some ⟨"__DecodeA64_SME", "decode_ST1B_MZx_P_BR_2x8"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_ST1H_MZx_P_BR_2x8"⟩
              else
                if r < 2348 then
                  some ⟨"__DecodeA64_SME", "decode_ST1W_MZx_P_BR_2x8"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_ST1D_MZx_P_BR_2x8"⟩
            else
              if r < 2351 then
                if r < 2350 then
                  some ⟨"__DecodeA64_SME", "decode_ST1B_MZx_P_BR_4x4"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_ST1H_MZx_P_BR_4x4"⟩
              else
                if r < 2352 then
                  some ⟨"__DecodeA64_SME", "decode_ST1W_MZx_P_BR_4x4"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_ST1D_MZx_P_BR_4x4"⟩
        else
          if r < 2361 then
            if r < 2357 then
              if r < 2355 then
                if r < 2354 then
                  some ⟨"__DecodeA64_SME", "decode_STNT1B_MZx_P_BR_2x8"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_STNT1H_MZx_P_BR_2x8"⟩
              else
                if r < 2356 then
                  some ⟨"__DecodeA64_SME", "decode_STNT1W_MZx_P_BR_2x8"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_STNT1D_MZx_P_BR_2x8"⟩
            else
              if r < 2359 then
                if r < 2358 then
                  some ⟨"__DecodeA64_SME", "decode_STNT1B_MZx_P_BR_4x4"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_STNT1H_MZx_P_BR_4x4"⟩
              else
                if r < 2360 then
                  some ⟨"__DecodeA64_SME", "decode_STNT1W_MZx_P_BR_4x4"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_STNT1D_MZx_P_BR_4x4"⟩
          else
            if r < 2365 then
              if r < 2363 then
                if r < 2362 then
                  some ⟨"__DecodeA64_SME", "decode_LD1B_MZx_P_BI_2x8"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_LD1H_MZx_P_BI_2x8"⟩
              else
                if r < 2364 then
                  some ⟨"__DecodeA64_SME", "decode_LD1W_MZx_P_BI_2x8"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_LD1D_MZx_P_BI_2x8"⟩
            else
              if r < 2367 then
                if r < 2366 then
                  some ⟨"__DecodeA64_SME", "decode_LDNT1B_MZx_P_BI_2x8"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_LDNT1H_MZx_P_BI_2x8"⟩
              else
                if r < 2368 then
                  some ⟨"__DecodeA64_SME", "decode_LDNT1W_MZx_P_BI_2x8"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_LDNT1D_MZx_P_BI_2x8"⟩
    else
      if r < 2401 then
        if r < 2385 then
          if r < 2377 then
            if r < 2373 then
              if r < 2371 then
                if r < 2370 then
                  some ⟨"__DecodeA64_SME", "decode_LD1B_MZx_P_BI_4x4"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_LD1H_MZx_P_BI_4x4"⟩
              else
                if r < 2372 then
                  some ⟨"__DecodeA64_SME", "decode_LD1W_MZx_P_BI_4x4"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_LD1D_MZx_P_BI_4x4"⟩
            else
              if r < 2375 then
                if r < 2374 then
                  some ⟨"__DecodeA64_SME", "decode_LDNT1B_MZx_P_BI_4x4"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_LDNT1H_MZx_P_BI_4x4"⟩
              else
                if r < 2376 then
                  some ⟨"__DecodeA64_SME", "decode_LDNT1W_MZx_P_BI_4x4"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_LDNT1D_MZx_P_BI_4x4"⟩
          else
            if r < 2381 then
              if r < 2379 then
                if r < 2378 then
                  some ⟨"__DecodeA64_SME", "decode_ST1B_MZx_P_BI_2x8"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_ST1H_MZx_P_BI_2x8"⟩
              else
                if r < 2380 then
                  some ⟨"__DecodeA64_SME", "decode_ST1W_MZx_P_BI_2x8"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_ST1D_MZx_P_BI_2x8"⟩
            else
              if r < 2383 then
                if r < 2382 then
                  some ⟨"__DecodeA64_SME", "decode_ST1B_MZx_P_BI_4x4"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_ST1H_MZx_P_BI_4x4"⟩
              else
                if r < 2384 then
                  some ⟨"__DecodeA64_SME", "decode_ST1W_MZx_P_BI_4x4"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_ST1D_MZx_P_BI_4x4"⟩
        else
          if r < 2393 then
            if r < 2389 then
              if r < 2387 then
                if r < 2386 then
                  some ⟨"__DecodeA64_SME", "decode_STNT1B_MZx_P_BI_2x8"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_STNT1H_MZx_P_BI_2x8"⟩
              else
                if r < 2388 then
                  some ⟨"__DecodeA64_SME", "decode_STNT1W_MZx_P_BI_2x8"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_STNT1D_MZx_P_BI_2x8"⟩
            else
              if r < 2391 then
                if r < 2390 then
                  some ⟨"__DecodeA64_SME", "decode_STNT1B_MZx_P_BI_4x4"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_STNT1H_MZx_P_BI_4x4"⟩
              else
                if r < 2392 then
                  some ⟨"__DecodeA64_SME", "decode_STNT1W_MZx_P_BI_4x4"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_STNT1D_MZx_P_BI_4x4"⟩
          else
            if r < 2397 then
              if r < 2395 then
                if r < 2394 then
                  some ⟨"__DecodeA64_SME", "decode_FADD_ZA_ZW_2x2"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_FSUB_ZA_ZW_2x2"⟩
              else
                if r < 2396 then
                  some ⟨"__DecodeA64_SME", "decode_FADD_ZA_ZW_4x4"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_FSUB_ZA_ZW_4x4"⟩
            else
              if r < 2399 then
                if r < 2398 then
                  some ⟨"__DecodeA64_SME", "decode_FMLA_ZA_ZZW_2x2"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_FMLS_ZA_ZZW_2x2"⟩
              else
                if r < 2400 then
                  some ⟨"__DecodeA64_SME", "decode_FMLA_ZA_ZZV_2x1"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_FMLS_ZA_ZZV_2x1"⟩
      else
        if r < 2417 then
          if r < 2409 then
            if r < 2405 then
              if r < 2403 then
                if r < 2402 then
                  some ⟨"__DecodeA64_SME", "decode_FMLA_ZA_ZZW_4x4"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_FMLS_ZA_ZZW_4x4"⟩
              else
                if r < 2404 then
                  some ⟨"__DecodeA64_SME", "decode_FMLA_ZA_ZZV_4x1"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_FMLS_ZA_ZZV_4x1"⟩
            else
              if r < 2407 then
                if r < 2406 then
                  some ⟨"__DecodeA64_SME", "decode_FMLA_ZA_ZZi_S2xi"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_FMLS_ZA_ZZi_S2xi"⟩
              else
                if r < 2408 then
                  some ⟨"__DecodeA64_SME", "decode_FMLA_ZA_ZZi_D2xi"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_FMLS_ZA_ZZi_D2xi"⟩
          else
            if r < 2413 then
              if r < 2411 then
                if r < 2410 then
                  some ⟨"__DecodeA64_SME", "decode_FMLA_ZA_ZZi_S4xi"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_FMLS_ZA_ZZi_S4xi"⟩
              else
                if r < 2412 then
                  some ⟨"__DecodeA64_SME", "decode_FMLA_ZA_ZZi_D4xi"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_FMLS_ZA_ZZi_D4xi"⟩
            else
              if r < 2415 then
                if r < 2414 then
                  some ⟨"__DecodeA64_SME", "decode_BFDOT_ZA_ZZW_2x2"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_BFDOT_ZA_ZZV_2x1"⟩
              else
                if r < 2416 then
                  some ⟨"__DecodeA64_SME", "decode_FDOT_ZA_ZZW_2x2"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_FDOT_ZA_ZZV_2x1"⟩
        else
          if r < 2425 then
            if r < 2421 then
              if r < 2419 then
                if r < 2418 then
                  some ⟨"__DecodeA64_SME", "decode_BFDOT_ZA_ZZW_4x4"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_BFDOT_ZA_ZZV_4x1"⟩
              else
                if r < 2420 then
                  some ⟨"__DecodeA64_SME", "decode_FDOT_ZA_ZZW_4x4"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_FDOT_ZA_ZZV_4x1"⟩
            else
              if r < 2423 then
                if r < 2422 then
                  some ⟨"__DecodeA64_SME", "decode_BFDOT_ZA_ZZi_2xi"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_BFDOT_ZA_ZZi_4xi"⟩
              else
                if r < 2424 then
                  some ⟨"__DecodeA64_SME", "decode_FDOT_ZA_ZZi_2xi"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_FDOT_ZA_ZZi_4xi"⟩
          else
            if r < 2429 then
              if r < 2427 then
                if r < 2426 then
                  some ⟨"__DecodeA64_SME", "decode_BFVDOT_ZA_ZZi_2xi"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_FVDOT_ZA_ZZi_2xi"⟩
              else
                if r < 2428 then
                  some ⟨"__DecodeA64_SME", "decode_BFMLAL_ZA_ZZV_1"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_BFMLAL_ZA_ZZW_2x2"⟩
            else
              if r < 2431 then
                if r < 2430 then
                  some ⟨"__DecodeA64_SME", "decode_BFMLAL_ZA_ZZV_2x1"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_BFMLAL_ZA_ZZW_4x4"⟩
              else
                if r < 2432 then
                  some ⟨"__DecodeA64_SME", "decode_BFMLAL_ZA_ZZV_4x1"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_BFMLSL_ZA_ZZV_1"⟩

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
