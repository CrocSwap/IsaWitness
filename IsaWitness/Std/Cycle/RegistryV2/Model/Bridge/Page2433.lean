/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
namespace Bridge

def SourceNames.page2433 (r : Int) : Option (Key model) :=
  if r < 2433 || r > 2560 then none
  else
    if r < 2497 then
      if r < 2465 then
        if r < 2449 then
          if r < 2441 then
            if r < 2437 then
              if r < 2435 then
                if r < 2434 then
                  some ⟨"__DecodeA64_SME", "decode_BFMLSL_ZA_ZZW_2x2"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_BFMLSL_ZA_ZZV_2x1"⟩
              else
                if r < 2436 then
                  some ⟨"__DecodeA64_SME", "decode_BFMLSL_ZA_ZZW_4x4"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_BFMLSL_ZA_ZZV_4x1"⟩
            else
              if r < 2439 then
                if r < 2438 then
                  some ⟨"__DecodeA64_SME", "decode_BFMLAL_ZA_ZZi_1"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_BFMLAL_ZA_ZZi_2xi"⟩
              else
                if r < 2440 then
                  some ⟨"__DecodeA64_SME", "decode_BFMLAL_ZA_ZZi_4xi"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_BFMLSL_ZA_ZZi_1"⟩
          else
            if r < 2445 then
              if r < 2443 then
                if r < 2442 then
                  some ⟨"__DecodeA64_SME", "decode_BFMLSL_ZA_ZZi_2xi"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_BFMLSL_ZA_ZZi_4xi"⟩
              else
                if r < 2444 then
                  some ⟨"__DecodeA64_SME", "decode_FMLAL_ZA_ZZV_1"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_FMLAL_ZA_ZZW_2x2"⟩
            else
              if r < 2447 then
                if r < 2446 then
                  some ⟨"__DecodeA64_SME", "decode_FMLAL_ZA_ZZV_2x1"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_FMLAL_ZA_ZZW_4x4"⟩
              else
                if r < 2448 then
                  some ⟨"__DecodeA64_SME", "decode_FMLAL_ZA_ZZV_4x1"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_FMLAL_ZA_ZZi_1"⟩
        else
          if r < 2457 then
            if r < 2453 then
              if r < 2451 then
                if r < 2450 then
                  some ⟨"__DecodeA64_SME", "decode_FMLAL_ZA_ZZi_2xi"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_FMLAL_ZA_ZZi_4xi"⟩
              else
                if r < 2452 then
                  some ⟨"__DecodeA64_SME", "decode_FMLSL_ZA_ZZV_1"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_FMLSL_ZA_ZZW_2x2"⟩
            else
              if r < 2455 then
                if r < 2454 then
                  some ⟨"__DecodeA64_SME", "decode_FMLSL_ZA_ZZV_2x1"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_FMLSL_ZA_ZZW_4x4"⟩
              else
                if r < 2456 then
                  some ⟨"__DecodeA64_SME", "decode_FMLSL_ZA_ZZV_4x1"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_FMLSL_ZA_ZZi_1"⟩
          else
            if r < 2461 then
              if r < 2459 then
                if r < 2458 then
                  some ⟨"__DecodeA64_SME", "decode_FMLSL_ZA_ZZi_2xi"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_FMLSL_ZA_ZZi_4xi"⟩
              else
                if r < 2460 then
                  some ⟨"__DecodeA64_SME", "decode_FMAX_MZ_ZZW_2x2"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_FMAX_MZ_ZZV_2x1"⟩
            else
              if r < 2463 then
                if r < 2462 then
                  some ⟨"__DecodeA64_SME", "decode_FMIN_MZ_ZZW_2x2"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_FMIN_MZ_ZZV_2x1"⟩
              else
                if r < 2464 then
                  some ⟨"__DecodeA64_SME", "decode_FMAX_MZ_ZZW_4x4"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_FMAX_MZ_ZZV_4x1"⟩
      else
        if r < 2481 then
          if r < 2473 then
            if r < 2469 then
              if r < 2467 then
                if r < 2466 then
                  some ⟨"__DecodeA64_SME", "decode_FMIN_MZ_ZZW_4x4"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_FMIN_MZ_ZZV_4x1"⟩
              else
                if r < 2468 then
                  some ⟨"__DecodeA64_SME", "decode_FMAXNM_MZ_ZZW_2x2"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_FMAXNM_MZ_ZZV_2x1"⟩
            else
              if r < 2471 then
                if r < 2470 then
                  some ⟨"__DecodeA64_SME", "decode_FMINNM_MZ_ZZW_2x2"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_FMINNM_MZ_ZZV_2x1"⟩
              else
                if r < 2472 then
                  some ⟨"__DecodeA64_SME", "decode_FMAXNM_MZ_ZZW_4x4"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_FMAXNM_MZ_ZZV_4x1"⟩
          else
            if r < 2477 then
              if r < 2475 then
                if r < 2474 then
                  some ⟨"__DecodeA64_SME", "decode_FMINNM_MZ_ZZW_4x4"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_FMINNM_MZ_ZZV_4x1"⟩
              else
                if r < 2476 then
                  some ⟨"__DecodeA64_SME", "decode_FCLAMP_MZ_ZZ_2"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_FCLAMP_MZ_ZZ_4"⟩
            else
              if r < 2479 then
                if r < 2478 then
                  some ⟨"__DecodeA64_SME", "decode_BFCVT_Z_MZ2__"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_FCVT_Z_MZ2__"⟩
              else
                if r < 2480 then
                  some ⟨"__DecodeA64_SME", "decode_BFCVTN_Z_MZ2__"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_FCVTN_Z_MZ2__"⟩
        else
          if r < 2489 then
            if r < 2485 then
              if r < 2483 then
                if r < 2482 then
                  some ⟨"__DecodeA64_SME", "decode_FCVTZU_MZ_Z_2"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_FCVTZU_MZ_Z_4"⟩
              else
                if r < 2484 then
                  some ⟨"__DecodeA64_SME", "decode_FCVTZS_MZ_Z_2"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_FCVTZS_MZ_Z_4"⟩
            else
              if r < 2487 then
                if r < 2486 then
                  some ⟨"__DecodeA64_SME", "decode_UCVTF_MZ_Z_2"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_UCVTF_MZ_Z_4"⟩
              else
                if r < 2488 then
                  some ⟨"__DecodeA64_SME", "decode_SCVTF_MZ_Z_2"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_SCVTF_MZ_Z_4"⟩
          else
            if r < 2493 then
              if r < 2491 then
                if r < 2490 then
                  some ⟨"__DecodeA64_SME", "decode_FRINTA_MZ_Z_2"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_FRINTM_MZ_Z_2"⟩
              else
                if r < 2492 then
                  some ⟨"__DecodeA64_SME", "decode_FRINTN_MZ_Z_2"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_FRINTP_MZ_Z_2"⟩
            else
              if r < 2495 then
                if r < 2494 then
                  some ⟨"__DecodeA64_SME", "decode_FRINTA_MZ_Z_4"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_FRINTM_MZ_Z_4"⟩
              else
                if r < 2496 then
                  some ⟨"__DecodeA64_SME", "decode_FRINTN_MZ_Z_4"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_FRINTP_MZ_Z_4"⟩
    else
      if r < 2529 then
        if r < 2513 then
          if r < 2505 then
            if r < 2501 then
              if r < 2499 then
                if r < 2498 then
                  some ⟨"__DecodeA64_SME", "decode_ADD_ZA_ZW_2x2"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_SUB_ZA_ZW_2x2"⟩
              else
                if r < 2500 then
                  some ⟨"__DecodeA64_SME", "decode_ADD_ZA_ZW_4x4"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_SUB_ZA_ZW_4x4"⟩
            else
              if r < 2503 then
                if r < 2502 then
                  some ⟨"__DecodeA64_SME", "decode_ADD_ZA_ZZW_2x2"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_SUB_ZA_ZZW_2x2"⟩
              else
                if r < 2504 then
                  some ⟨"__DecodeA64_SME", "decode_ADD_ZA_ZZV_2x1"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_SUB_ZA_ZZV_2x1"⟩
          else
            if r < 2509 then
              if r < 2507 then
                if r < 2506 then
                  some ⟨"__DecodeA64_SME", "decode_ADD_ZA_ZZW_4x4"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_SUB_ZA_ZZW_4x4"⟩
              else
                if r < 2508 then
                  some ⟨"__DecodeA64_SME", "decode_ADD_ZA_ZZV_4x1"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_SUB_ZA_ZZV_4x1"⟩
            else
              if r < 2511 then
                if r < 2510 then
                  some ⟨"__DecodeA64_SME", "decode_UDOT_ZA_ZZW_2x2"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_SDOT_ZA_ZZW_2x2"⟩
              else
                if r < 2512 then
                  some ⟨"__DecodeA64_SME", "decode_USDOT_ZA_ZZW_S2x2"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_UDOT_ZA_ZZV_2x1"⟩
        else
          if r < 2521 then
            if r < 2517 then
              if r < 2515 then
                if r < 2514 then
                  some ⟨"__DecodeA64_SME", "decode_SDOT_ZA_ZZV_2x1"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_USDOT_ZA_ZZV_S2x1"⟩
              else
                if r < 2516 then
                  some ⟨"__DecodeA64_SME", "decode_SUDOT_ZA_ZZV_S2x1"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_UDOT_ZA_ZZW_4x4"⟩
            else
              if r < 2519 then
                if r < 2518 then
                  some ⟨"__DecodeA64_SME", "decode_SDOT_ZA_ZZW_4x4"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_USDOT_ZA_ZZW_S4x4"⟩
              else
                if r < 2520 then
                  some ⟨"__DecodeA64_SME", "decode_UDOT_ZA_ZZV_4x1"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_SDOT_ZA_ZZV_4x1"⟩
          else
            if r < 2525 then
              if r < 2523 then
                if r < 2522 then
                  some ⟨"__DecodeA64_SME", "decode_USDOT_ZA_ZZV_S4x1"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_SUDOT_ZA_ZZV_S4x1"⟩
              else
                if r < 2524 then
                  some ⟨"__DecodeA64_SME", "decode_UDOT_ZA_ZZi_S2xi"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_SDOT_ZA_ZZi_S2xi"⟩
            else
              if r < 2527 then
                if r < 2526 then
                  some ⟨"__DecodeA64_SME", "decode_USDOT_ZA_ZZi_S2xi"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_SUDOT_ZA_ZZi_S2xi"⟩
              else
                if r < 2528 then
                  some ⟨"__DecodeA64_SME", "decode_UDOT_ZA_ZZi_D2xi"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_SDOT_ZA_ZZi_D2xi"⟩
      else
        if r < 2545 then
          if r < 2537 then
            if r < 2533 then
              if r < 2531 then
                if r < 2530 then
                  some ⟨"__DecodeA64_SME", "decode_UDOT_ZA_ZZi_S4xi"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_SDOT_ZA_ZZi_S4xi"⟩
              else
                if r < 2532 then
                  some ⟨"__DecodeA64_SME", "decode_USDOT_ZA_ZZi_S4xi"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_SUDOT_ZA_ZZi_S4xi"⟩
            else
              if r < 2535 then
                if r < 2534 then
                  some ⟨"__DecodeA64_SME", "decode_UDOT_ZA_ZZi_D4xi"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_SDOT_ZA_ZZi_D4xi"⟩
              else
                if r < 2536 then
                  some ⟨"__DecodeA64_SME", "decode_UVDOT_ZA_ZZi_S4xi"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_SVDOT_ZA_ZZi_S4xi"⟩
          else
            if r < 2541 then
              if r < 2539 then
                if r < 2538 then
                  some ⟨"__DecodeA64_SME", "decode_USVDOT_ZA_ZZi_S4xi"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_SUVDOT_ZA_ZZi_S4xi"⟩
              else
                if r < 2540 then
                  some ⟨"__DecodeA64_SME", "decode_UVDOT_ZA_ZZi_D4xi"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_SVDOT_ZA_ZZi_D4xi"⟩
            else
              if r < 2543 then
                if r < 2542 then
                  some ⟨"__DecodeA64_SME", "decode_UDOT_ZA32_ZZW_2x2"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_SDOT_ZA32_ZZW_2x2"⟩
              else
                if r < 2544 then
                  some ⟨"__DecodeA64_SME", "decode_UDOT_ZA32_ZZV_2x1"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_SDOT_ZA32_ZZV_2x1"⟩
        else
          if r < 2553 then
            if r < 2549 then
              if r < 2547 then
                if r < 2546 then
                  some ⟨"__DecodeA64_SME", "decode_UDOT_ZA32_ZZW_4x4"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_SDOT_ZA32_ZZW_4x4"⟩
              else
                if r < 2548 then
                  some ⟨"__DecodeA64_SME", "decode_UDOT_ZA32_ZZV_4x1"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_SDOT_ZA32_ZZV_4x1"⟩
            else
              if r < 2551 then
                if r < 2550 then
                  some ⟨"__DecodeA64_SME", "decode_UDOT_ZA32_ZZi_2xi"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_SDOT_ZA32_ZZi_2xi"⟩
              else
                if r < 2552 then
                  some ⟨"__DecodeA64_SME", "decode_UDOT_ZA32_ZZi_4xi"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_SDOT_ZA32_ZZi_4xi"⟩
          else
            if r < 2557 then
              if r < 2555 then
                if r < 2554 then
                  some ⟨"__DecodeA64_SME", "decode_UVDOT_ZA32_ZZi_2xi"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_SVDOT_ZA32_ZZi_2xi"⟩
              else
                if r < 2556 then
                  some ⟨"__DecodeA64_SME", "decode_UMLALL_ZA_ZZV_1"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_UMLSLL_ZA_ZZV_1"⟩
            else
              if r < 2559 then
                if r < 2558 then
                  some ⟨"__DecodeA64_SME", "decode_SMLALL_ZA_ZZV_1"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_SMLSLL_ZA_ZZV_1"⟩
              else
                if r < 2560 then
                  some ⟨"__DecodeA64_SME", "decode_USMLALL_ZA_ZZV_S"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_UMLALL_ZA_ZZW_2x2"⟩

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
