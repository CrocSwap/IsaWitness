/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
namespace Bridge

def SourceNames.page2689 (r : Int) : Option (Key model) :=
  if r < 2689 || r > 2812 then none
  else
    if r < 2751 then
      if r < 2720 then
        if r < 2704 then
          if r < 2696 then
            if r < 2692 then
              if r < 2690 then
                some ⟨"__DecodeA64_SME", "decode_UQRSHR_Z_MZ4__"⟩
              else
                if r < 2691 then
                  some ⟨"__DecodeA64_SME", "decode_SQRSHRU_Z_MZ4__"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_SQCVT_Z_MZ2__"⟩
            else
              if r < 2694 then
                if r < 2693 then
                  some ⟨"__DecodeA64_SME", "decode_UQCVT_Z_MZ2__"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_SQCVTU_Z_MZ2__"⟩
              else
                if r < 2695 then
                  some ⟨"__DecodeA64_SME", "decode_SQCVTN_Z_MZ4__"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_UQCVTN_Z_MZ4__"⟩
          else
            if r < 2700 then
              if r < 2698 then
                if r < 2697 then
                  some ⟨"__DecodeA64_SME", "decode_SQCVTUN_Z_MZ4__"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_SQCVT_Z_MZ4__"⟩
              else
                if r < 2699 then
                  some ⟨"__DecodeA64_SME", "decode_UQCVT_Z_MZ4__"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_SQCVTU_Z_MZ4__"⟩
            else
              if r < 2702 then
                if r < 2701 then
                  some ⟨"__DecodeA64_SME", "decode_ZIP_MZ_ZZ_2"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_UZP_MZ_ZZ_2"⟩
              else
                if r < 2703 then
                  some ⟨"__DecodeA64_SME", "decode_ZIP_MZ_ZZ_2Q"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_UZP_MZ_ZZ_2Q"⟩
        else
          if r < 2712 then
            if r < 2708 then
              if r < 2706 then
                if r < 2705 then
                  some ⟨"__DecodeA64_SME", "decode_ZIP_MZ_Z_4"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_UZP_MZ_Z_4"⟩
              else
                if r < 2707 then
                  some ⟨"__DecodeA64_SME", "decode_ZIP_MZ_Z_4Q"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_UZP_MZ_Z_4Q"⟩
            else
              if r < 2710 then
                if r < 2709 then
                  some ⟨"__DecodeA64_SME", "decode_SEL_MZ_P_ZZ_2"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_SEL_MZ_P_ZZ_4"⟩
              else
                if r < 2711 then
                  some ⟨"__DecodeA64_SME", "decode_BMOPA_ZA_PP_ZZ_32"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_BMOPS_ZA_PP_ZZ_32"⟩
          else
            if r < 2716 then
              if r < 2714 then
                if r < 2713 then
                  some ⟨"__DecodeA64_SME", "decode_SMOPA_ZA32_PP_ZZ_16"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_UMOPA_ZA32_PP_ZZ_16"⟩
              else
                if r < 2715 then
                  some ⟨"__DecodeA64_SME", "decode_SMOPS_ZA32_PP_ZZ_16"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_UMOPS_ZA32_PP_ZZ_16"⟩
            else
              if r < 2718 then
                if r < 2717 then
                  some ⟨"__DecodeA64_SME", "decode_LUTI2_Z_ZTZ__"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_LUTI4_Z_ZTZ__"⟩
              else
                if r < 2719 then
                  some ⟨"__DecodeA64_SME", "decode_LUTI2_MZ2_ZTZ_1"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_LUTI4_MZ2_ZTZ_1"⟩
      else
        if r < 2735 then
          if r < 2727 then
            if r < 2723 then
              if r < 2721 then
                some ⟨"__DecodeA64_SME", "decode_LUTI2_MZ4_ZTZ_1"⟩
              else
                if r < 2722 then
                  some ⟨"__DecodeA64_SME", "decode_LUTI4_MZ4_ZTZ_1"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_LDR_ZT_BR__"⟩
            else
              if r < 2725 then
                if r < 2724 then
                  some ⟨"__DecodeA64_SME", "decode_STR_ZT_BR__"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_ZERO_ZT_I__"⟩
              else
                if r < 2726 then
                  some ⟨"__DecodeA64_SME", "decode_MOVT_R_ZT__"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_MOVT_ZT_R__"⟩
          else
            if r < 2731 then
              if r < 2729 then
                if r < 2728 then
                  some ⟨"__DecodeA64_SVE", "decode_RDSVL_R_I__"⟩
                else
                  some ⟨"__DecodeA64_SVE", "decode_ADDSPL_R_RI__"⟩
              else
                if r < 2730 then
                  some ⟨"__DecodeA64_SVE", "decode_ADDSVL_R_RI__"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_ZERO_ZA1_RI_2"⟩
            else
              if r < 2733 then
                if r < 2732 then
                  some ⟨"__DecodeA64_SME", "decode_ZERO_ZA1_RI_4"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_ZERO_ZA2_RI_1"⟩
              else
                if r < 2734 then
                  some ⟨"__DecodeA64_SME", "decode_ZERO_ZA2_RI_2"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_ZERO_ZA2_RI_4"⟩
        else
          if r < 2743 then
            if r < 2739 then
              if r < 2737 then
                if r < 2736 then
                  some ⟨"__DecodeA64_SME", "decode_ZERO_ZA4_RI_1"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_ZERO_ZA4_RI_2"⟩
              else
                if r < 2738 then
                  some ⟨"__DecodeA64_SME", "decode_ZERO_ZA4_RI_4"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_LUTI2_MZ2_ZTZ_8"⟩
            else
              if r < 2741 then
                if r < 2740 then
                  some ⟨"__DecodeA64_SME", "decode_LUTI4_MZ2_ZTZ_8"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_LUTI2_MZ4_ZTZ_4"⟩
              else
                if r < 2742 then
                  some ⟨"__DecodeA64_SME", "decode_LUTI4_MZ4_ZTZ_4"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_MOVAZ_Z_RZA_B"⟩
          else
            if r < 2747 then
              if r < 2745 then
                if r < 2744 then
                  some ⟨"__DecodeA64_SME", "decode_MOVAZ_Z_RZA_H"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_MOVAZ_Z_RZA_W"⟩
              else
                if r < 2746 then
                  some ⟨"__DecodeA64_SME", "decode_MOVAZ_Z_RZA_D"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_MOVAZ_Z_RZA_Q"⟩
            else
              if r < 2749 then
                if r < 2748 then
                  some ⟨"__DecodeA64_SME", "decode_MOVAZ_MZ2_ZA_B1"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_MOVAZ_MZ2_ZA_H1"⟩
              else
                if r < 2750 then
                  some ⟨"__DecodeA64_SME", "decode_MOVAZ_MZ2_ZA_W1"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_MOVAZ_MZ2_ZA_D1"⟩
    else
      if r < 2782 then
        if r < 2766 then
          if r < 2758 then
            if r < 2754 then
              if r < 2752 then
                some ⟨"__DecodeA64_SME", "decode_MOVAZ_MZ4_ZA_B1"⟩
              else
                if r < 2753 then
                  some ⟨"__DecodeA64_SME", "decode_MOVAZ_MZ4_ZA_H1"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_MOVAZ_MZ4_ZA_W1"⟩
            else
              if r < 2756 then
                if r < 2755 then
                  some ⟨"__DecodeA64_SME", "decode_MOVAZ_MZ4_ZA_D1"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_MOVAZ_MZ_ZA2_1"⟩
              else
                if r < 2757 then
                  some ⟨"__DecodeA64_SME", "decode_MOVAZ_MZ_ZA4_1"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_FMOPA_ZA_PP_ZZ_16"⟩
          else
            if r < 2762 then
              if r < 2760 then
                if r < 2759 then
                  some ⟨"__DecodeA64_SME", "decode_FMOPS_ZA_PP_ZZ_16"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_BFMOPA_ZA_PP_ZZ_16"⟩
              else
                if r < 2761 then
                  some ⟨"__DecodeA64_SME", "decode_BFMOPS_ZA_PP_ZZ_16"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_FADD_ZA_ZW_2x2_16"⟩
            else
              if r < 2764 then
                if r < 2763 then
                  some ⟨"__DecodeA64_SME", "decode_FSUB_ZA_ZW_2x2_16"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_BFADD_ZA_ZW_2x2_16"⟩
              else
                if r < 2765 then
                  some ⟨"__DecodeA64_SME", "decode_BFSUB_ZA_ZW_2x2_16"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_FADD_ZA_ZW_4x4_16"⟩
        else
          if r < 2774 then
            if r < 2770 then
              if r < 2768 then
                if r < 2767 then
                  some ⟨"__DecodeA64_SME", "decode_FSUB_ZA_ZW_4x4_16"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_BFADD_ZA_ZW_4x4_16"⟩
              else
                if r < 2769 then
                  some ⟨"__DecodeA64_SME", "decode_BFSUB_ZA_ZW_4x4_16"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_FMLA_ZA_ZZW_2x2_16"⟩
            else
              if r < 2772 then
                if r < 2771 then
                  some ⟨"__DecodeA64_SME", "decode_FMLS_ZA_ZZW_2x2_16"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_BFMLA_ZA_ZZW_2x2_16"⟩
              else
                if r < 2773 then
                  some ⟨"__DecodeA64_SME", "decode_BFMLS_ZA_ZZW_2x2_16"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_FMLA_ZA_ZZV_2x1_16"⟩
          else
            if r < 2778 then
              if r < 2776 then
                if r < 2775 then
                  some ⟨"__DecodeA64_SME", "decode_FMLS_ZA_ZZV_2x1_16"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_BFMLA_ZA_ZZV_2x1_16"⟩
              else
                if r < 2777 then
                  some ⟨"__DecodeA64_SME", "decode_BFMLS_ZA_ZZV_2x1_16"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_FMLA_ZA_ZZW_4x4_16"⟩
            else
              if r < 2780 then
                if r < 2779 then
                  some ⟨"__DecodeA64_SME", "decode_FMLS_ZA_ZZW_4x4_16"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_BFMLA_ZA_ZZW_4x4_16"⟩
              else
                if r < 2781 then
                  some ⟨"__DecodeA64_SME", "decode_BFMLS_ZA_ZZW_4x4_16"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_FMLA_ZA_ZZV_4x1_16"⟩
      else
        if r < 2797 then
          if r < 2789 then
            if r < 2785 then
              if r < 2783 then
                some ⟨"__DecodeA64_SME", "decode_FMLS_ZA_ZZV_4x1_16"⟩
              else
                if r < 2784 then
                  some ⟨"__DecodeA64_SME", "decode_BFMLA_ZA_ZZV_4x1_16"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_BFMLS_ZA_ZZV_4x1_16"⟩
            else
              if r < 2787 then
                if r < 2786 then
                  some ⟨"__DecodeA64_SME", "decode_FMLA_ZA_ZZi_H2xi"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_FMLS_ZA_ZZi_H2xi"⟩
              else
                if r < 2788 then
                  some ⟨"__DecodeA64_SME", "decode_BFMLA_ZA_ZZi_H2xi"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_BFMLS_ZA_ZZi_H2xi"⟩
          else
            if r < 2793 then
              if r < 2791 then
                if r < 2790 then
                  some ⟨"__DecodeA64_SME", "decode_FMLA_ZA_ZZi_H4xi"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_FMLS_ZA_ZZi_H4xi"⟩
              else
                if r < 2792 then
                  some ⟨"__DecodeA64_SME", "decode_BFMLA_ZA_ZZi_H4xi"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_BFMLS_ZA_ZZi_H4xi"⟩
            else
              if r < 2795 then
                if r < 2794 then
                  some ⟨"__DecodeA64_SME", "decode_BFMAX_MZ_ZZW_2x2"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_BFMAX_MZ_ZZV_2x1"⟩
              else
                if r < 2796 then
                  some ⟨"__DecodeA64_SME", "decode_BFMIN_MZ_ZZW_2x2"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_BFMIN_MZ_ZZV_2x1"⟩
        else
          if r < 2805 then
            if r < 2801 then
              if r < 2799 then
                if r < 2798 then
                  some ⟨"__DecodeA64_SME", "decode_BFMAX_MZ_ZZW_4x4"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_BFMAX_MZ_ZZV_4x1"⟩
              else
                if r < 2800 then
                  some ⟨"__DecodeA64_SME", "decode_BFMIN_MZ_ZZW_4x4"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_BFMIN_MZ_ZZV_4x1"⟩
            else
              if r < 2803 then
                if r < 2802 then
                  some ⟨"__DecodeA64_SME", "decode_BFMAXNM_MZ_ZZW_2x2"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_BFMAXNM_MZ_ZZV_2x1"⟩
              else
                if r < 2804 then
                  some ⟨"__DecodeA64_SME", "decode_BFMINNM_MZ_ZZW_2x2"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_BFMINNM_MZ_ZZV_2x1"⟩
          else
            if r < 2809 then
              if r < 2807 then
                if r < 2806 then
                  some ⟨"__DecodeA64_SME", "decode_BFMAXNM_MZ_ZZW_4x4"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_BFMAXNM_MZ_ZZV_4x1"⟩
              else
                if r < 2808 then
                  some ⟨"__DecodeA64_SME", "decode_BFMINNM_MZ_ZZW_4x4"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_BFMINNM_MZ_ZZV_4x1"⟩
            else
              if r < 2811 then
                if r < 2810 then
                  some ⟨"__DecodeA64_SME", "decode_FCVT_MZ2_Z__"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_FCVTL_MZ2_Z__"⟩
              else
                if r < 2812 then
                  some ⟨"__DecodeA64_SME", "decode_BFCLAMP_MZ_ZZ_2"⟩
                else
                  some ⟨"__DecodeA64_SME", "decode_BFCLAMP_MZ_ZZ_4"⟩

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
