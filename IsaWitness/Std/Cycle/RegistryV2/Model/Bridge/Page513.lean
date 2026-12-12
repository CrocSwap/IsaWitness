/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
namespace Bridge

def SourceNames.page513 (r : Int) : Option (Key model) :=
  if r < 513 || r > 640 then none
  else
    if r < 577 then
      if r < 545 then
        if r < 529 then
          if r < 521 then
            if r < 517 then
              if r < 515 then
                if r < 514 then
                  some ⟨"__DecodeA64_LoadStore", "decode_ld3_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_ld4_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb"⟩
              else
                if r < 516 then
                  some ⟨"__DecodeA64_LoadStore", "decode_ld4_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_st1_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb"⟩
            else
              if r < 519 then
                if r < 518 then
                  some ⟨"__DecodeA64_LoadStore", "decode_st1_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_st2_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb"⟩
              else
                if r < 520 then
                  some ⟨"__DecodeA64_LoadStore", "decode_st2_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_st3_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb"⟩
          else
            if r < 525 then
              if r < 523 then
                if r < 522 then
                  some ⟨"__DecodeA64_LoadStore", "decode_st3_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_st4_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb"⟩
              else
                if r < 524 then
                  some ⟨"__DecodeA64_LoadStore", "decode_st4_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_ld64b_aarch64_instrs_memory_atomicops_ld_acc"⟩
            else
              if r < 527 then
                if r < 526 then
                  some ⟨"__DecodeA64_LoadStore", "decode_ldadd_aarch64_instrs_memory_atomicops_ld"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_ldaddb_aarch64_instrs_memory_atomicops_ld"⟩
              else
                if r < 528 then
                  some ⟨"__DecodeA64_LoadStore", "decode_ldaddh_aarch64_instrs_memory_atomicops_ld"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_ldclr_aarch64_instrs_memory_atomicops_ld"⟩
        else
          if r < 537 then
            if r < 533 then
              if r < 531 then
                if r < 530 then
                  some ⟨"__DecodeA64_LoadStore", "decode_ldclrb_aarch64_instrs_memory_atomicops_ld"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_ldclrh_aarch64_instrs_memory_atomicops_ld"⟩
              else
                if r < 532 then
                  some ⟨"__DecodeA64_LoadStore", "decode_ldeor_aarch64_instrs_memory_atomicops_ld"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_ldeorb_aarch64_instrs_memory_atomicops_ld"⟩
            else
              if r < 535 then
                if r < 534 then
                  some ⟨"__DecodeA64_LoadStore", "decode_ldeorh_aarch64_instrs_memory_atomicops_ld"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_ldset_aarch64_instrs_memory_atomicops_ld"⟩
              else
                if r < 536 then
                  some ⟨"__DecodeA64_LoadStore", "decode_ldsetb_aarch64_instrs_memory_atomicops_ld"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_ldseth_aarch64_instrs_memory_atomicops_ld"⟩
          else
            if r < 541 then
              if r < 539 then
                if r < 538 then
                  some ⟨"__DecodeA64_LoadStore", "decode_ldsmax_aarch64_instrs_memory_atomicops_ld"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_ldsmaxb_aarch64_instrs_memory_atomicops_ld"⟩
              else
                if r < 540 then
                  some ⟨"__DecodeA64_LoadStore", "decode_ldsmaxh_aarch64_instrs_memory_atomicops_ld"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_ldsmin_aarch64_instrs_memory_atomicops_ld"⟩
            else
              if r < 543 then
                if r < 542 then
                  some ⟨"__DecodeA64_LoadStore", "decode_ldsminb_aarch64_instrs_memory_atomicops_ld"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_ldsminh_aarch64_instrs_memory_atomicops_ld"⟩
              else
                if r < 544 then
                  some ⟨"__DecodeA64_LoadStore", "decode_ldumax_aarch64_instrs_memory_atomicops_ld"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_ldumaxb_aarch64_instrs_memory_atomicops_ld"⟩
      else
        if r < 561 then
          if r < 553 then
            if r < 549 then
              if r < 547 then
                if r < 546 then
                  some ⟨"__DecodeA64_LoadStore", "decode_ldumaxh_aarch64_instrs_memory_atomicops_ld"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_ldumin_aarch64_instrs_memory_atomicops_ld"⟩
              else
                if r < 548 then
                  some ⟨"__DecodeA64_LoadStore", "decode_lduminb_aarch64_instrs_memory_atomicops_ld"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_lduminh_aarch64_instrs_memory_atomicops_ld"⟩
            else
              if r < 551 then
                if r < 550 then
                  some ⟨"__DecodeA64_LoadStore", "decode_ldap1_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb_ordered"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_stl1_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb_ordered"⟩
              else
                if r < 552 then
                  some ⟨"__DecodeA64_LoadStore", "decode_ldapr_aarch64_instrs_memory_ordered_rcpc"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_ldapr_aarch64_instrs_memory_ordered_rcpc_writeback"⟩
          else
            if r < 557 then
              if r < 555 then
                if r < 554 then
                  some ⟨"__DecodeA64_LoadStore", "decode_ldaprb_aarch64_instrs_memory_ordered_rcpc"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_ldaprh_aarch64_instrs_memory_ordered_rcpc"⟩
              else
                if r < 556 then
                  some ⟨"__DecodeA64_LoadStore", "decode_ldapur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_ldapurb_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl"⟩
            else
              if r < 559 then
                if r < 558 then
                  some ⟨"__DecodeA64_LoadStore", "decode_ldapurh_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_ldapursb_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl"⟩
              else
                if r < 560 then
                  some ⟨"__DecodeA64_LoadStore", "decode_ldapursh_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_ldapursw_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl"⟩
        else
          if r < 569 then
            if r < 565 then
              if r < 563 then
                if r < 562 then
                  some ⟨"__DecodeA64_LoadStore", "decode_stlur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_stlurb_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl"⟩
              else
                if r < 564 then
                  some ⟨"__DecodeA64_LoadStore", "decode_stlurh_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_ldapur_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_ordered"⟩
            else
              if r < 567 then
                if r < 566 then
                  some ⟨"__DecodeA64_LoadStore", "decode_stlur_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_ordered"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_ldar_aarch64_instrs_memory_ordered"⟩
              else
                if r < 568 then
                  some ⟨"__DecodeA64_LoadStore", "decode_ldarb_aarch64_instrs_memory_ordered"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_ldarh_aarch64_instrs_memory_ordered"⟩
          else
            if r < 573 then
              if r < 571 then
                if r < 570 then
                  some ⟨"__DecodeA64_LoadStore", "decode_ldlar_aarch64_instrs_memory_ordered"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_ldlarb_aarch64_instrs_memory_ordered"⟩
              else
                if r < 572 then
                  some ⟨"__DecodeA64_LoadStore", "decode_ldlarh_aarch64_instrs_memory_ordered"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_stllr_aarch64_instrs_memory_ordered"⟩
            else
              if r < 575 then
                if r < 574 then
                  some ⟨"__DecodeA64_LoadStore", "decode_stllrb_aarch64_instrs_memory_ordered"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_stllrh_aarch64_instrs_memory_ordered"⟩
              else
                if r < 576 then
                  some ⟨"__DecodeA64_LoadStore", "decode_stlr_aarch64_instrs_memory_ordered"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_stlr_aarch64_instrs_memory_ordered_writeback"⟩
    else
      if r < 609 then
        if r < 593 then
          if r < 585 then
            if r < 581 then
              if r < 579 then
                if r < 578 then
                  some ⟨"__DecodeA64_LoadStore", "decode_stlrb_aarch64_instrs_memory_ordered"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_stlrh_aarch64_instrs_memory_ordered"⟩
              else
                if r < 580 then
                  some ⟨"__DecodeA64_LoadStore", "decode_ldaxp_aarch64_instrs_memory_exclusive_pair"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_ldxp_aarch64_instrs_memory_exclusive_pair"⟩
            else
              if r < 583 then
                if r < 582 then
                  some ⟨"__DecodeA64_LoadStore", "decode_stlxp_aarch64_instrs_memory_exclusive_pair"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_stxp_aarch64_instrs_memory_exclusive_pair"⟩
              else
                if r < 584 then
                  some ⟨"__DecodeA64_LoadStore", "decode_ldaxr_aarch64_instrs_memory_exclusive_single"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_ldaxrb_aarch64_instrs_memory_exclusive_single"⟩
          else
            if r < 589 then
              if r < 587 then
                if r < 586 then
                  some ⟨"__DecodeA64_LoadStore", "decode_ldaxrh_aarch64_instrs_memory_exclusive_single"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_ldxr_aarch64_instrs_memory_exclusive_single"⟩
              else
                if r < 588 then
                  some ⟨"__DecodeA64_LoadStore", "decode_ldxrb_aarch64_instrs_memory_exclusive_single"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_ldxrh_aarch64_instrs_memory_exclusive_single"⟩
            else
              if r < 591 then
                if r < 590 then
                  some ⟨"__DecodeA64_LoadStore", "decode_stlxr_aarch64_instrs_memory_exclusive_single"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_stlxrb_aarch64_instrs_memory_exclusive_single"⟩
              else
                if r < 592 then
                  some ⟨"__DecodeA64_LoadStore", "decode_stlxrh_aarch64_instrs_memory_exclusive_single"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_stxr_aarch64_instrs_memory_exclusive_single"⟩
        else
          if r < 601 then
            if r < 597 then
              if r < 595 then
                if r < 594 then
                  some ⟨"__DecodeA64_LoadStore", "decode_stxrb_aarch64_instrs_memory_exclusive_single"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_stxrh_aarch64_instrs_memory_exclusive_single"⟩
              else
                if r < 596 then
                  some ⟨"__DecodeA64_LoadStore", "decode_ldclrp_aarch64_instrs_memory_atomicops_ld_128_ldclrp"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_ldg_aarch64_instrs_integer_tags_mcgettag"⟩
            else
              if r < 599 then
                if r < 598 then
                  some ⟨"__DecodeA64_LoadStore", "decode_ldgm_aarch64_instrs_integer_tags_mcgettagarray"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_ldiapp_aarch64_instrs_memory_ordered_pair_ldiapp"⟩
              else
                if r < 600 then
                  some ⟨"__DecodeA64_LoadStore", "decode_ldnp_gen_aarch64_instrs_memory_pair_general_no_alloc"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_stnp_gen_aarch64_instrs_memory_pair_general_no_alloc"⟩
          else
            if r < 605 then
              if r < 603 then
                if r < 602 then
                  some ⟨"__DecodeA64_LoadStore", "decode_ldnp_fpsimd_aarch64_instrs_memory_pair_simdfp_no_alloc"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_stnp_fpsimd_aarch64_instrs_memory_pair_simdfp_no_alloc"⟩
              else
                if r < 604 then
                  some ⟨"__DecodeA64_LoadStore", "decode_ldp_fpsimd_aarch64_instrs_memory_pair_simdfp_post_idx"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_ldp_fpsimd_aarch64_instrs_memory_pair_simdfp_pre_idx"⟩
            else
              if r < 607 then
                if r < 606 then
                  some ⟨"__DecodeA64_LoadStore", "decode_ldp_fpsimd_aarch64_instrs_memory_pair_simdfp_offset"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_stp_fpsimd_aarch64_instrs_memory_pair_simdfp_post_idx"⟩
              else
                if r < 608 then
                  some ⟨"__DecodeA64_LoadStore", "decode_stp_fpsimd_aarch64_instrs_memory_pair_simdfp_pre_idx"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_stp_fpsimd_aarch64_instrs_memory_pair_simdfp_offset"⟩
      else
        if r < 625 then
          if r < 617 then
            if r < 613 then
              if r < 611 then
                if r < 610 then
                  some ⟨"__DecodeA64_LoadStore", "decode_ldp_gen_aarch64_instrs_memory_pair_general_post_idx"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_ldp_gen_aarch64_instrs_memory_pair_general_pre_idx"⟩
              else
                if r < 612 then
                  some ⟨"__DecodeA64_LoadStore", "decode_ldp_gen_aarch64_instrs_memory_pair_general_offset"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_ldpsw_aarch64_instrs_memory_pair_general_post_idx"⟩
            else
              if r < 615 then
                if r < 614 then
                  some ⟨"__DecodeA64_LoadStore", "decode_ldpsw_aarch64_instrs_memory_pair_general_pre_idx"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_ldpsw_aarch64_instrs_memory_pair_general_offset"⟩
              else
                if r < 616 then
                  some ⟨"__DecodeA64_LoadStore", "decode_stp_gen_aarch64_instrs_memory_pair_general_post_idx"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_stp_gen_aarch64_instrs_memory_pair_general_pre_idx"⟩
          else
            if r < 621 then
              if r < 619 then
                if r < 618 then
                  some ⟨"__DecodeA64_LoadStore", "decode_stp_gen_aarch64_instrs_memory_pair_general_offset"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_ldr_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_post_idx"⟩
              else
                if r < 620 then
                  some ⟨"__DecodeA64_LoadStore", "decode_ldr_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_pre_idx"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_ldr_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_unsigned"⟩
            else
              if r < 623 then
                if r < 622 then
                  some ⟨"__DecodeA64_LoadStore", "decode_str_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_post_idx"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_str_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_pre_idx"⟩
              else
                if r < 624 then
                  some ⟨"__DecodeA64_LoadStore", "decode_str_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_unsigned"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_ldr_lit_gen_aarch64_instrs_memory_literal_general"⟩
        else
          if r < 633 then
            if r < 629 then
              if r < 627 then
                if r < 626 then
                  some ⟨"__DecodeA64_LoadStore", "decode_ldrsw_lit_aarch64_instrs_memory_literal_general"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_prfm_lit_aarch64_instrs_memory_literal_general"⟩
              else
                if r < 628 then
                  some ⟨"__DecodeA64_LoadStore", "decode_ldr_lit_fpsimd_aarch64_instrs_memory_literal_simdfp"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_post_idx"⟩
            else
              if r < 631 then
                if r < 630 then
                  some ⟨"__DecodeA64_LoadStore", "decode_ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_pre_idx"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned"⟩
              else
                if r < 632 then
                  some ⟨"__DecodeA64_LoadStore", "decode_ldrb_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_ldrb_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx"⟩
          else
            if r < 637 then
              if r < 635 then
                if r < 634 then
                  some ⟨"__DecodeA64_LoadStore", "decode_ldrb_imm_aarch64_instrs_memory_single_general_immediate_unsigned"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_ldrh_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx"⟩
              else
                if r < 636 then
                  some ⟨"__DecodeA64_LoadStore", "decode_ldrh_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_ldrh_imm_aarch64_instrs_memory_single_general_immediate_unsigned"⟩
            else
              if r < 639 then
                if r < 638 then
                  some ⟨"__DecodeA64_LoadStore", "decode_ldrsb_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_ldrsb_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx"⟩
              else
                if r < 640 then
                  some ⟨"__DecodeA64_LoadStore", "decode_ldrsb_imm_aarch64_instrs_memory_single_general_immediate_unsigned"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_ldrsh_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx"⟩

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
