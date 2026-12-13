/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.SimdRouting

@[expose] public section

/-! Scratch probe: BranchExcSys segment - as a route table (D776). -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode.SimdRouting
set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.Groups.BranchExcSys.Whole

def routes : List Route :=
  [
    ⟨.both (.slice 10 22 3489992#22) (.both (.slice 6 3 6#3) (.slice 0 5 31#5)), 63⟩,
    ⟨.both (.slice 10 22 3489992#22) (.both (.slice 6 3 7#3) (.slice 0 5 31#5)), 65⟩,
    ⟨.slice 0 32 3573563487#32, 66⟩,
    ⟨.slice 26 6 5#6, 67⟩,
    ⟨.slice 26 6 37#6, 68⟩,
    ⟨.both (.slice 24 8 84#8) (.slice 4 1 0#1), 69⟩,
    ⟨.both (.slice 24 8 84#8) (.slice 4 1 1#1), 70⟩,
    ⟨.both (.slice 10 22 3510208#22) (.slice 0 5 0#5), 90⟩,
    ⟨.both (.slice 25 7 107#7) (.slice 11 13 2017#13), 91⟩,
    ⟨.both (.slice 10 22 3508160#22) (.slice 0 5 0#5), 92⟩,
    ⟨.both (.slice 25 7 107#7) (.slice 11 13 993#13), 93⟩,
    ⟨.both (.slice 10 22 3512256#22) (.slice 0 5 0#5), 94⟩,
    ⟨.both (.slice 11 21 1756129#21) (.slice 0 10 1023#10), 95⟩,
    ⟨.both (.slice 21 11 1697#11) (.slice 0 5 0#5), 96⟩,
    ⟨.both (.slice 8 24 13959972#24) (.slice 0 6 31#6), 97⟩,
    ⟨.slice 0 32 3573753119#32, 98⟩,
    ⟨.slice 0 32 3573752543#32, 99⟩,
    ⟨.slice 0 32 3573752479#32, 100⟩,
    ⟨.slice 0 32 3573752031#32, 101⟩,
    ⟨.slice 0 32 3573752351#32, 102⟩,
    ⟨.slice 0 32 3573752447#32, 103⟩,
    ⟨.both (.slice 12 20 872498#20) (.slice 0 5 31#5), 104⟩,
    ⟨.slice 0 32 3573751839#32, 105⟩,
    ⟨.slice 0 32 3573752383#32, 106⟩,
    ⟨.slice 0 32 3573751967#32, 107⟩,
    ⟨.slice 0 32 3573751999#32, 108⟩,
    ⟨.slice 0 32 3573752415#32, 109⟩,
    ⟨.slice 0 32 3573751903#32, 110⟩,
    ⟨.slice 0 32 3573751935#32, 111⟩,
    ⟨.slice 0 32 3573751871#32, 112⟩,
    ⟨.slice 24 7 53#7, 117⟩,
    ⟨.slice 24 7 52#7, 118⟩,
    ⟨.slice 0 32 3573563423#32, 123⟩,
    ⟨.both (.slice 12 20 872499#20) (.slice 0 8 95#8), 124⟩,
    ⟨.both (.slice 21 11 1701#11) (.slice 0 5 1#5), 192⟩,
    ⟨.both (.slice 21 11 1701#11) (.slice 0 5 2#5), 193⟩,
    ⟨.both (.slice 21 11 1701#11) (.slice 0 5 3#5), 194⟩,
    ⟨.both (.slice 12 20 872499#20) (.slice 0 8 191#8), 195⟩,
    ⟨.slice 0 32 3602842592#32, 196⟩,
    ⟨.both (.slice 12 20 872499#20) (.slice 0 8 159#8), 197⟩,
    ⟨.both (.slice 12 20 872499#20) (.slice 0 10 575#10), 198⟩,
    ⟨.slice 0 32 3600745440#32, 203⟩,
    ⟨.both (.slice 11 21 1758177#21) (.slice 0 10 1023#10), 204⟩,
    ⟨.both (.slice 21 11 1698#11) (.slice 0 5 0#5), 478⟩,
    ⟨.both (.slice 21 11 1696#11) (.slice 0 5 2#5), 479⟩,
    ⟨.both (.slice 12 20 872499#20) (.slice 0 8 223#8), 483⟩,
    ⟨.slice 20 12 3415#12, 699⟩,
    ⟨.slice 20 12 3413#12, 700⟩,
    ⟨.slice 20 12 3411#12, 701⟩,
    ⟨.slice 20 12 3409#12, 702⟩,
    ⟨.both (.slice 19 13 6816#13) (.both (.slice 12 4 4#4) (.slice 0 5 31#5)), 703⟩,
    ⟨.both (.slice 10 22 3489992#22) (.both (.slice 6 3 4#3) (.slice 0 5 31#5)), 712⟩,
    ⟨.both (.slice 10 22 3489992#22) (.both (.slice 6 3 5#3) (.slice 0 5 31#5)), 714⟩,
    ⟨.slice 0 32 3573756159#32, 768⟩,
    ⟨.both (.slice 21 11 1696#11) (.slice 0 5 3#5), 846⟩,
    ⟨.both (.slice 21 11 1696#11) (.slice 0 5 1#5), 999⟩,
    ⟨.slice 19 13 6817#13, 1004⟩,
    ⟨.slice 19 13 6821#13, 1005⟩,
    ⟨.slice 19 13 6825#13, 1006⟩,
    ⟨.slice 24 7 55#7, 1009⟩,
    ⟨.slice 24 7 54#7, 1010⟩,
    ⟨.both (.slice 21 11 1699#11) (.slice 0 5 0#5), 1011⟩,
    ⟨.slice 0 32 3573756031#32, 1012⟩,
    ⟨.slice 5 27 111745411#27, 1015⟩,
    ⟨.slice 5 27 111745419#27, 1016⟩,
    ⟨.slice 5 27 111679616#27, 1028⟩,
    ⟨.slice 5 27 111679617#27, 1029⟩,
    ⟨.slice 0 32 3573563455#32, 1030⟩,
    ⟨.slice 0 32 3573752063#32, 1033⟩
  ]

noncomputable def actions (pc : Int) (w : BitVec 32) : List (SailM Unit) :=
  [
    (decode_autia_aarch64_instrs_integer_pac_autia_hint (fld w 5 3) (fld w 8 4)),
    (decode_autib_aarch64_instrs_integer_pac_autib_hint (fld w 5 3) (fld w 8 4)),
    if ((((((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access w
        8)])) != 0#1) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access w
        9)])) != 0#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access w
        10)])) != 0#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access w
        11)])) != 0#1)) : Bool) then sailThrow ((.Error_ConstrainedUnpredictable
        ())) else (do (decode_axflag_aarch64_instrs_integer_flags_axflag (fld w 8 4))),
    (decode_b_uncond_aarch64_instrs_branch_unconditional_immediate (fld w 0 26) (fld w 31 1)),
    (decode_bl_aarch64_instrs_branch_unconditional_immediate (fld w 0 26) (fld w 31 1)),
    (decode_b_cond_aarch64_instrs_branch_conditional_cond (fld w 0 4) (fld w 5 19)),
    (decode_bc_cond_aarch64_instrs_branch_conditional_hinted (fld w 0 4) (fld w 5 19)),
    (decode_blr_aarch64_instrs_branch_unconditional_register (fld w 0 5) (fld w 5 5) (fld w 10
        1) (fld w 11 1) (fld w 21 2) (fld w 24 1)),
    (decode_blra_aarch64_instrs_branch_unconditional_register (fld w 0 5) (fld w 5 5) (fld w 10
        1) (fld w 11 1) (fld w 21 2) (fld w 24 1)),
    (decode_br_aarch64_instrs_branch_unconditional_register (fld w 0 5) (fld w 5 5) (fld w 10
        1) (fld w 11 1) (fld w 21 2) (fld w 24 1)),
    (decode_bra_aarch64_instrs_branch_unconditional_register (fld w 0 5) (fld w 5 5) (fld w 10
        1) (fld w 11 1) (fld w 21 2) (fld w 24 1)),
    (decode_ret_aarch64_instrs_branch_unconditional_register (fld w 0 5) (fld w 5 5) (fld w 10
        1) (fld w 11 1) (fld w 21 2) (fld w 24 1)),
    (decode_reta_aarch64_instrs_branch_unconditional_register (fld w 0 5) (fld w 5 5) (fld w 10
        1) (fld w 11 1) (fld w 21 2) (fld w 24 1)),
    (decode_brk_aarch64_instrs_system_exceptions_debug_breakpoint (fld w 5 16)),
    (decode_bti_aarch64_instrs_system_hints (fld w 5 3) (fld w 8 4)),
    (decode_chkfeat_aarch64_instrs_system_hints (fld w 5 3) (fld w 8 4)),
    (decode_clrbhb_aarch64_instrs_system_hints (fld w 5 3) (fld w 8 4)),
    (decode_csdb_aarch64_instrs_system_hints (fld w 5 3) (fld w 8 4)),
    (decode_dgh_aarch64_instrs_system_hints (fld w 5 3) (fld w 8 4)),
    (decode_esb_aarch64_instrs_system_hints (fld w 5 3) (fld w 8 4)),
    (decode_gcsb_aarch64_instrs_system_hints (fld w 5 3) (fld w 8 4)),
    (decode_hint_aarch64_instrs_system_hints (fld w 5 3) (fld w 8 4)),
    (decode_nop_aarch64_instrs_system_hints (fld w 5 3) (fld w 8 4)),
    (decode_psb_aarch64_instrs_system_hints (fld w 5 3) (fld w 8 4)),
    (decode_sev_aarch64_instrs_system_hints (fld w 5 3) (fld w 8 4)),
    (decode_sevl_aarch64_instrs_system_hints (fld w 5 3) (fld w 8 4)),
    (decode_tsb_aarch64_instrs_system_hints (fld w 5 3) (fld w 8 4)),
    (decode_wfe_aarch64_instrs_system_hints (fld w 5 3) (fld w 8 4)),
    (decode_wfi_aarch64_instrs_system_hints (fld w 5 3) (fld w 8 4)),
    (decode_yield_aarch64_instrs_system_hints (fld w 5 3) (fld w 8 4)),
    (decode_cbnz_aarch64_instrs_branch_conditional_compare (fld w 0 5) (fld w 5 19) (fld w 24
        1) (fld w 31 1)),
    (decode_cbz_aarch64_instrs_branch_conditional_compare (fld w 0 5) (fld w 5 19) (fld w 24 1) (fld
        w 31 1)),
    if ((((((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access w
        8)])) != 0#1) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access w
        9)])) != 0#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access w
        10)])) != 0#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access w
        11)])) != 0#1)) : Bool) then sailThrow ((.Error_ConstrainedUnpredictable
        ())) else (do (decode_cfinv_aarch64_instrs_integer_flags_cfinv (fld w 8 4))),
    (decode_clrex_aarch64_instrs_system_monitors (fld w 8 4)),
    (decode_dcps1_aarch64_instrs_system_exceptions_debug_exception (fld w 0 2) (fld w 5 16)),
    (decode_dcps2_aarch64_instrs_system_exceptions_debug_exception (fld w 0 2) (fld w 5 16)),
    (decode_dcps3_aarch64_instrs_system_exceptions_debug_exception (fld w 0 2) (fld w 5 16)),
    (decode_dmb_aarch64_instrs_system_barriers_dmb (fld w 5 2) (fld w 8 4)),
    (decode_drps_aarch64_instrs_branch_unconditional_dret ()),
    (decode_dsb_aarch64_instrs_system_barriers_dsb (fld w 5 2) (fld w 8 4)),
    (decode_dsb_aarch64_instrs_system_barriers_dsb_nxs (fld w 10 2)),
    (decode_eret_aarch64_instrs_branch_unconditional_eret (fld w 0 5) (fld w 5 5) (fld w 10 1) (fld
        w 11 1)),
    (decode_ereta_aarch64_instrs_branch_unconditional_eret (fld w 0 5) (fld w 5 5) (fld w 10 1) (fld
        w 11 1)),
    (decode_hlt_aarch64_instrs_system_exceptions_debug_halt (fld w 5 16)),
    (decode_hvc_aarch64_instrs_system_exceptions_runtime_hvc (fld w 5 16)),
    (decode_isb_aarch64_instrs_system_barriers_isb (fld w 5 2) (fld w 8 4)),
    (decode_mrrs_aarch64_instrs_system_register_system_128 (fld w 0 5) (fld w 5 3) (fld w 8 4) (fld
        w 12 4) (fld w 16 3) (fld w 19 1) (fld w 21 1)),
    (decode_msrr_aarch64_instrs_system_register_system_128 (fld w 0 5) (fld w 5 3) (fld w 8 4) (fld
        w 12 4) (fld w 16 3) (fld w 19 1) (fld w 21 1)),
    (decode_mrs_aarch64_instrs_system_register_system (fld w 0 5) (fld w 5 3) (fld w 8 4) (fld w 12
        4) (fld w 16 3) (fld w 19 1) (fld w 21 1)),
    (decode_msr_reg_aarch64_instrs_system_register_system (fld w 0 5) (fld w 5 3) (fld w 8 4) (fld w
        12 4) (fld w 16 3) (fld w 19 1) (fld w 21 1)),
    (decode_msr_imm_aarch64_instrs_system_register_cpsr (fld w 5 3) (fld w 8 4) (fld w 16 3)),
    (decode_pacia_aarch64_instrs_integer_pac_pacia_hint (fld w 5 3) (fld w 8 4)),
    (decode_pacib_aarch64_instrs_integer_pac_pacib_hint (fld w 5 3) (fld w 8 4)),
    if ((((((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access w
        8)])) != 0#1) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access w
        9)])) != 0#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access w
        10)])) != 0#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access w
        11)])) != 0#1)) : Bool) then sailThrow ((.Error_ConstrainedUnpredictable
        ())) else (do (decode_sb_aarch64_instrs_system_barriers_sb (fld w 5 2) (fld w 8 4))),
    (decode_smc_aarch64_instrs_system_exceptions_runtime_smc (fld w 5 16)),
    (decode_svc_aarch64_instrs_system_exceptions_runtime_svc (fld w 5 16)),
    (decode_sys_aarch64_instrs_system_sysops (fld w 0 5) (fld w 5 3) (fld w 8 4) (fld w 12 4) (fld w
        16 3) (fld w 21 1)),
    (decode_sysl_aarch64_instrs_system_sysops (fld w 0 5) (fld w 5 3) (fld w 8 4) (fld w 12 4) (fld
        w 16 3) (fld w 21 1)),
    (decode_sysp_aarch64_instrs_system_sysops_128 (fld w 0 5) (fld w 5 3) (fld w 8 4) (fld w 12
        4) (fld w 16 3) (fld w 21 1)),
    (decode_tbnz_aarch64_instrs_branch_conditional_test (fld w 0 5) (fld w 5 14) (fld w 19 5) (fld w
        24 1) (fld w 31 1)),
    (decode_tbz_aarch64_instrs_branch_conditional_test (fld w 0 5) (fld w 5 14) (fld w 19 5) (fld w
        24 1) (fld w 31 1)),
    (decode_tcancel_aarch64_instrs_system_tme_tcancel (fld w 5 16)),
    (decode_tcommit_aarch64_instrs_system_tme_tcommit ()),
    (decode_tstart_aarch64_instrs_system_tme_tstart (fld w 0 5)),
    (decode_ttest_aarch64_instrs_system_tme_ttest (fld w 0 5)),
    (decode_wfet_aarch64_instrs_system_sysinstwithreg_wfet (fld w 0 5)),
    (decode_wfit_aarch64_instrs_system_sysinstwithreg_wfit (fld w 0 5)),
    if ((((((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access w
        8)])) != 0#1) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access w
        9)])) != 0#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access w
        10)])) != 0#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access w
        11)])) != 0#1)) : Bool) then sailThrow ((.Error_ConstrainedUnpredictable
        ())) else (do (decode_xaflag_aarch64_instrs_integer_flags_xaflag (fld w 8 4))),
    (decode_xpac_aarch64_instrs_integer_pac_strip_hint ())
  ]

noncomputable def entries (pc : Int) (word : BitVec 32) : List Arm :=
  routes.zipWith (fun r a => ⟨r, a⟩) (actions pc word)

theorem entries_routes (pc : Int) (word : BitVec 32) :
    (entries pc word).map Arm.route = routes := by
  rfl

theorem exactSegment (pc : Int) (word : BitVec 32) :
    __DecodeA64_BranchExcSys pc word = runTerminal word (entries pc word) := by
  unfold __DecodeA64_BranchExcSys entries routes actions
  simp (config := {decide := true}) only [List.zipWith, runTerminal, terminalFallback, fld,
      Guard.test,
    Sail.BitVec.extractLsb, BitVec.extractLsb, Sail.BitVec.castWidth_eq, Nat.reduceSub,
        Nat.reduceAdd,
    singletonSlice, BitVec.extractLsb'_eq_self, Bool.and_assoc, Bool.or_assoc] <;> rfl

end IsaWitness.ModelIface.Decode.Groups.BranchExcSys.Whole
