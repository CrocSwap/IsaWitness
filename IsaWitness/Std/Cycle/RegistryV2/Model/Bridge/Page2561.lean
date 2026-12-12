/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
namespace Bridge

def SourceNames.page2561 (r : Int) : Option (Key model) :=
  if r < 2561 || r > 2688 then none
  else
    if r < 2625 then
      if r < 2593 then
        if r < 2577 then
          if r < 2569 then
            if r < 2565 then
              if r < 2563 then
                if r < 2562 then
                  some ⟨"__DecodeA64_SME", "decode_UMLSLL_ZA_ZZW_2x2"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_SMLALL_ZA_ZZW_2x2"⟩
              else
                if r < 2564 then
                  some ⟨"__DecodeA64_SME", "decode_SMLSLL_ZA_ZZW_2x2"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_USMLALL_ZA_ZZW_S2x2"⟩
            else
              if r < 2567 then
                if r < 2566 then
                  some ⟨"__DecodeA64_SME", "decode_UMLALL_ZA_ZZV_2x1"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_UMLSLL_ZA_ZZV_2x1"⟩
              else
                if r < 2568 then
                  some ⟨"__DecodeA64_SME", "decode_SMLALL_ZA_ZZV_2x1"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_SMLSLL_ZA_ZZV_2x1"⟩
          else
            if r < 2573 then
              if r < 2571 then
                if r < 2570 then
                  some ⟨"__DecodeA64_SME", "decode_USMLALL_ZA_ZZV_S2x1"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_SUMLALL_ZA_ZZV_S2x1"⟩
              else
                if r < 2572 then
                  some ⟨"__DecodeA64_SME", "decode_UMLALL_ZA_ZZW_4x4"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_UMLSLL_ZA_ZZW_4x4"⟩
            else
              if r < 2575 then
                if r < 2574 then
                  some ⟨"__DecodeA64_SME", "decode_SMLALL_ZA_ZZW_4x4"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_SMLSLL_ZA_ZZW_4x4"⟩
              else
                if r < 2576 then
                  some ⟨"__DecodeA64_SME", "decode_USMLALL_ZA_ZZW_S4x4"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_UMLALL_ZA_ZZV_4x1"⟩
        else
          if r < 2585 then
            if r < 2581 then
              if r < 2579 then
                if r < 2578 then
                  some ⟨"__DecodeA64_SME", "decode_UMLSLL_ZA_ZZV_4x1"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_SMLALL_ZA_ZZV_4x1"⟩
              else
                if r < 2580 then
                  some ⟨"__DecodeA64_SME", "decode_SMLSLL_ZA_ZZV_4x1"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_USMLALL_ZA_ZZV_S4x1"⟩
            else
              if r < 2583 then
                if r < 2582 then
                  some ⟨"__DecodeA64_SME", "decode_SUMLALL_ZA_ZZV_S4x1"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_UMLALL_ZA_ZZi_S"⟩
              else
                if r < 2584 then
                  some ⟨"__DecodeA64_SME", "decode_UMLSLL_ZA_ZZi_S"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_SMLALL_ZA_ZZi_S"⟩
          else
            if r < 2589 then
              if r < 2587 then
                if r < 2586 then
                  some ⟨"__DecodeA64_SME", "decode_SMLSLL_ZA_ZZi_S"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_USMLALL_ZA_ZZi_S"⟩
              else
                if r < 2588 then
                  some ⟨"__DecodeA64_SME", "decode_SUMLALL_ZA_ZZi_S"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_UMLALL_ZA_ZZi_D"⟩
            else
              if r < 2591 then
                if r < 2590 then
                  some ⟨"__DecodeA64_SME", "decode_UMLSLL_ZA_ZZi_D"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_SMLALL_ZA_ZZi_D"⟩
              else
                if r < 2592 then
                  some ⟨"__DecodeA64_SME", "decode_SMLSLL_ZA_ZZi_D"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_UMLALL_ZA_ZZi_S2xi"⟩
      else
        if r < 2609 then
          if r < 2601 then
            if r < 2597 then
              if r < 2595 then
                if r < 2594 then
                  some ⟨"__DecodeA64_SME", "decode_UMLSLL_ZA_ZZi_S2xi"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_SMLALL_ZA_ZZi_S2xi"⟩
              else
                if r < 2596 then
                  some ⟨"__DecodeA64_SME", "decode_SMLSLL_ZA_ZZi_S2xi"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_USMLALL_ZA_ZZi_S2xi"⟩
            else
              if r < 2599 then
                if r < 2598 then
                  some ⟨"__DecodeA64_SME", "decode_SUMLALL_ZA_ZZi_S2xi"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_UMLALL_ZA_ZZi_D2xi"⟩
              else
                if r < 2600 then
                  some ⟨"__DecodeA64_SME", "decode_UMLSLL_ZA_ZZi_D2xi"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_SMLALL_ZA_ZZi_D2xi"⟩
          else
            if r < 2605 then
              if r < 2603 then
                if r < 2602 then
                  some ⟨"__DecodeA64_SME", "decode_SMLSLL_ZA_ZZi_D2xi"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_UMLALL_ZA_ZZi_S4xi"⟩
              else
                if r < 2604 then
                  some ⟨"__DecodeA64_SME", "decode_UMLSLL_ZA_ZZi_S4xi"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_SMLALL_ZA_ZZi_S4xi"⟩
            else
              if r < 2607 then
                if r < 2606 then
                  some ⟨"__DecodeA64_SME", "decode_SMLSLL_ZA_ZZi_S4xi"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_USMLALL_ZA_ZZi_S4xi"⟩
              else
                if r < 2608 then
                  some ⟨"__DecodeA64_SME", "decode_SUMLALL_ZA_ZZi_S4xi"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_UMLALL_ZA_ZZi_D4xi"⟩
        else
          if r < 2617 then
            if r < 2613 then
              if r < 2611 then
                if r < 2610 then
                  some ⟨"__DecodeA64_SME", "decode_UMLSLL_ZA_ZZi_D4xi"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_SMLALL_ZA_ZZi_D4xi"⟩
              else
                if r < 2612 then
                  some ⟨"__DecodeA64_SME", "decode_SMLSLL_ZA_ZZi_D4xi"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_UMLAL_ZA_ZZV_1"⟩
            else
              if r < 2615 then
                if r < 2614 then
                  some ⟨"__DecodeA64_SME", "decode_UMLSL_ZA_ZZV_1"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_SMLAL_ZA_ZZV_1"⟩
              else
                if r < 2616 then
                  some ⟨"__DecodeA64_SME", "decode_SMLSL_ZA_ZZV_1"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_UMLAL_ZA_ZZW_2x2"⟩
          else
            if r < 2621 then
              if r < 2619 then
                if r < 2618 then
                  some ⟨"__DecodeA64_SME", "decode_UMLSL_ZA_ZZW_2x2"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_SMLAL_ZA_ZZW_2x2"⟩
              else
                if r < 2620 then
                  some ⟨"__DecodeA64_SME", "decode_SMLSL_ZA_ZZW_2x2"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_UMLAL_ZA_ZZV_2x1"⟩
            else
              if r < 2623 then
                if r < 2622 then
                  some ⟨"__DecodeA64_SME", "decode_UMLSL_ZA_ZZV_2x1"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_SMLAL_ZA_ZZV_2x1"⟩
              else
                if r < 2624 then
                  some ⟨"__DecodeA64_SME", "decode_SMLSL_ZA_ZZV_2x1"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_UMLAL_ZA_ZZW_4x4"⟩
    else
      if r < 2657 then
        if r < 2641 then
          if r < 2633 then
            if r < 2629 then
              if r < 2627 then
                if r < 2626 then
                  some ⟨"__DecodeA64_SME", "decode_UMLSL_ZA_ZZW_4x4"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_SMLAL_ZA_ZZW_4x4"⟩
              else
                if r < 2628 then
                  some ⟨"__DecodeA64_SME", "decode_SMLSL_ZA_ZZW_4x4"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_UMLAL_ZA_ZZV_4x1"⟩
            else
              if r < 2631 then
                if r < 2630 then
                  some ⟨"__DecodeA64_SME", "decode_UMLSL_ZA_ZZV_4x1"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_SMLAL_ZA_ZZV_4x1"⟩
              else
                if r < 2632 then
                  some ⟨"__DecodeA64_SME", "decode_SMLSL_ZA_ZZV_4x1"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_UMLAL_ZA_ZZi_1"⟩
          else
            if r < 2637 then
              if r < 2635 then
                if r < 2634 then
                  some ⟨"__DecodeA64_SME", "decode_UMLSL_ZA_ZZi_1"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_SMLAL_ZA_ZZi_1"⟩
              else
                if r < 2636 then
                  some ⟨"__DecodeA64_SME", "decode_SMLSL_ZA_ZZi_1"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_UMLAL_ZA_ZZi_2xi"⟩
            else
              if r < 2639 then
                if r < 2638 then
                  some ⟨"__DecodeA64_SME", "decode_UMLSL_ZA_ZZi_2xi"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_SMLAL_ZA_ZZi_2xi"⟩
              else
                if r < 2640 then
                  some ⟨"__DecodeA64_SME", "decode_SMLSL_ZA_ZZi_2xi"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_UMLAL_ZA_ZZi_4xi"⟩
        else
          if r < 2649 then
            if r < 2645 then
              if r < 2643 then
                if r < 2642 then
                  some ⟨"__DecodeA64_SME", "decode_UMLSL_ZA_ZZi_4xi"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_SMLAL_ZA_ZZi_4xi"⟩
              else
                if r < 2644 then
                  some ⟨"__DecodeA64_SME", "decode_SMLSL_ZA_ZZi_4xi"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_UMAX_MZ_ZZW_2x2"⟩
            else
              if r < 2647 then
                if r < 2646 then
                  some ⟨"__DecodeA64_SME", "decode_SMAX_MZ_ZZW_2x2"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_UMAX_MZ_ZZV_2x1"⟩
              else
                if r < 2648 then
                  some ⟨"__DecodeA64_SME", "decode_SMAX_MZ_ZZV_2x1"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_UMAX_MZ_ZZW_4x4"⟩
          else
            if r < 2653 then
              if r < 2651 then
                if r < 2650 then
                  some ⟨"__DecodeA64_SME", "decode_SMAX_MZ_ZZW_4x4"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_UMAX_MZ_ZZV_4x1"⟩
              else
                if r < 2652 then
                  some ⟨"__DecodeA64_SME", "decode_SMAX_MZ_ZZV_4x1"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_UMIN_MZ_ZZW_2x2"⟩
            else
              if r < 2655 then
                if r < 2654 then
                  some ⟨"__DecodeA64_SME", "decode_SMIN_MZ_ZZW_2x2"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_UMIN_MZ_ZZV_2x1"⟩
              else
                if r < 2656 then
                  some ⟨"__DecodeA64_SME", "decode_SMIN_MZ_ZZV_2x1"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_UMIN_MZ_ZZW_4x4"⟩
      else
        if r < 2673 then
          if r < 2665 then
            if r < 2661 then
              if r < 2659 then
                if r < 2658 then
                  some ⟨"__DecodeA64_SME", "decode_SMIN_MZ_ZZW_4x4"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_UMIN_MZ_ZZV_4x1"⟩
              else
                if r < 2660 then
                  some ⟨"__DecodeA64_SME", "decode_SMIN_MZ_ZZV_4x1"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_URSHL_MZ_ZZW_2x2"⟩
            else
              if r < 2663 then
                if r < 2662 then
                  some ⟨"__DecodeA64_SME", "decode_SRSHL_MZ_ZZW_2x2"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_URSHL_MZ_ZZV_2x1"⟩
              else
                if r < 2664 then
                  some ⟨"__DecodeA64_SME", "decode_SRSHL_MZ_ZZV_2x1"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_URSHL_MZ_ZZW_4x4"⟩
          else
            if r < 2669 then
              if r < 2667 then
                if r < 2666 then
                  some ⟨"__DecodeA64_SME", "decode_SRSHL_MZ_ZZW_4x4"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_URSHL_MZ_ZZV_4x1"⟩
              else
                if r < 2668 then
                  some ⟨"__DecodeA64_SME", "decode_SRSHL_MZ_ZZV_4x1"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_SQDMULH_MZ_ZZW_2x2"⟩
            else
              if r < 2671 then
                if r < 2670 then
                  some ⟨"__DecodeA64_SME", "decode_SQDMULH_MZ_ZZV_2x1"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_SQDMULH_MZ_ZZW_4x4"⟩
              else
                if r < 2672 then
                  some ⟨"__DecodeA64_SME", "decode_SQDMULH_MZ_ZZV_4x1"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_ADD_MZ_ZZV_2x1"⟩
        else
          if r < 2681 then
            if r < 2677 then
              if r < 2675 then
                if r < 2674 then
                  some ⟨"__DecodeA64_SME", "decode_ADD_MZ_ZZV_4x1"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_UCLAMP_MZ_ZZ_2"⟩
              else
                if r < 2676 then
                  some ⟨"__DecodeA64_SME", "decode_SCLAMP_MZ_ZZ_2"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_UCLAMP_MZ_ZZ_4"⟩
            else
              if r < 2679 then
                if r < 2678 then
                  some ⟨"__DecodeA64_SME", "decode_SCLAMP_MZ_ZZ_4"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_UUNPK_MZ_Z_2"⟩
              else
                if r < 2680 then
                  some ⟨"__DecodeA64_SME", "decode_SUNPK_MZ_Z_2"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_UUNPK_MZ_Z_4"⟩
          else
            if r < 2685 then
              if r < 2683 then
                if r < 2682 then
                  some ⟨"__DecodeA64_SME", "decode_SUNPK_MZ_Z_4"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_SQRSHR_Z_MZ2__"⟩
              else
                if r < 2684 then
                  some ⟨"__DecodeA64_SME", "decode_UQRSHR_Z_MZ2__"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_SQRSHRU_Z_MZ2__"⟩
            else
              if r < 2687 then
                if r < 2686 then
                  some ⟨"__DecodeA64_SME", "decode_SQRSHRN_Z_MZ4__"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_UQRSHRN_Z_MZ4__"⟩
              else
                if r < 2688 then
                  some ⟨"__DecodeA64_SME", "decode_SQRSHRUN_Z_MZ4__"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_SQRSHR_Z_MZ4__"⟩

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
