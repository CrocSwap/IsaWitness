/******************************************************************************/
/*  BSD 3-clause Clear License                                                */
/*                                                                            */
/*  Copyright (c) 2023                                                        */
/*    Arm Limited (or its affiliates),                                        */
/*    Thomas Bauereiss,                                                       */
/*    Brian Campbell,                                                         */
/*    Alasdair Armstrong,                                                     */
/*    Alastair Reid,                                                          */
/*    Peter Sewell                                                            */
/*                                                                            */
/*  All rights reserved.                                                      */
/*                                                                            */
/*  Redistribution and use in source and binary forms, with or without        */
/*  modification, are permitted (subject to the limitations in the            */
/*  disclaimer below) provided that the following conditions are met:         */
/*                                                                            */
/*    * Redistributions of source code must retain the above copyright        */
/*      notice, this list of conditions and the following disclaimer.         */
/*    * Redistributions in binary form must reproduce the above copyright     */
/*      notice, this list of conditions and the following disclaimer in the   */
/*      documentation and/or other materials provided with the distribution.  */
/*    * Neither the name of ARM Limited nor the names of its contributors     */
/*      may be used to endorse or promote products derived from this          */
/*      software without specific prior written permission.                   */
/*                                                                            */
/*  NO EXPRESS OR IMPLIED LICENSES TO ANY PARTY'S PATENT RIGHTS ARE GRANTED   */
/*  BY THIS LICENSE. THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND   */
/*  CONTRIBUTORS "AS IS" AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING,    */
/*  BUT NOT LIMITED TO, THE IMPLIED WARRANTIES OF MERCHANTABILITY AND         */
/*  FITNESS FOR A PARTICULAR PURPOSE ARE DISCLAIMED.  IN NO EVENT SHALL THE   */
/*  COPYRIGHT HOLDER OR CONTRIBUTORS BE LIABLE FOR ANY DIRECT, INDIRECT,      */
/*  INCIDENTAL, SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES (INCLUDING, BUT  */
/*  NOT LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES; LOSS OF      */
/*  USE, DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON    */
/*  ANY THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT   */
/*  (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE OF  */
/*  THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.         */
/******************************************************************************/


// C27c / C39 / S28: implementation configuration is selected once per execution.
// Apply AFTER C27a, C27b and S27 in BOTH Lean and Isla.
// Existing NUM_BREAKPOINTS, NUM_WATCHPOINTS, __num_ctx_breakpoints hold the values.
// Their source initializers are -1 (unset); profile configuration can pin legal values.
// InitFeatureImpl fills unset values AFTER feature overrides; getters also ensure setup.
// Once selected, reads do not draw again. Repeated InitFeatureImpl is idempotent
// for a fixed feature/profile configuration. Invalid explicit profiles assert, never clamp.
// Arm ARM debug capability ranges and context-aware subset:
// https://support.arm.com/documentation/ddi0487/mb/-Part-D-The-AArch64-System-Level-Architecture/-Chapter-D2-AArch64-Self-hosted-Debug/-D2-9-Watchpoint-exceptions/-D2-9-1-About-Watchpoint-exceptions
// https://support.arm.com/documentation/ddi0597/2020-12/Shared-Pseudocode/Shared-Debug?lang=en

val C27cEnsureDebugConfig : unit -> unit

function C27cEnsureDebugConfig () = {
    let 'limit = if Havev8p9Debug() & not_bool(HaveAArch32EL(EL1)) then 64 else 16;
    if NUM_BREAKPOINTS == negate(1) then {
        NUM_BREAKPOINTS = (undefined : range(2, 'limit))
    };
    assert(NUM_BREAKPOINTS >= 2 & NUM_BREAKPOINTS <= limit);
    if NUM_WATCHPOINTS == negate(1) then {
        NUM_WATCHPOINTS = (undefined : range(2, 'limit))
    };
    assert(NUM_WATCHPOINTS >= 2 & NUM_WATCHPOINTS <= limit);
    let 'breakpoints = NUM_BREAKPOINTS;
    assert(breakpoints >= 2 & breakpoints <= limit);
    if __num_ctx_breakpoints == negate(1) then {
        __num_ctx_breakpoints = (undefined : range(1, 'breakpoints))
    };
    assert(__num_ctx_breakpoints >= 1 & __num_ctx_breakpoints <= breakpoints);
    return()
}

// C27c: getNumBreakpoints
val getNumBreakpoints : unit -> int

function getNumBreakpoints () = {
    C27cEnsureDebugConfig();
    return(NUM_BREAKPOINTS)
}

// C27c: getNumWatchpoints
val getNumWatchpoints : unit -> int

function getNumWatchpoints () = {
    C27cEnsureDebugConfig();
    return(NUM_WATCHPOINTS)
}

// C27c: getNumCtxBreakpoints
val getNumCtxBreakpoints : unit -> int

function getNumCtxBreakpoints () = {
    C27cEnsureDebugConfig();
    return(__num_ctx_breakpoints)
}

// C27c: NumContextAwareBreakpointsImplemented
val NumContextAwareBreakpointsImplemented : forall 'b. int('b) -> int

function NumContextAwareBreakpointsImplemented b = {
    C27cEnsureDebugConfig();
    assert(b == NUM_BREAKPOINTS);
    return(__num_ctx_breakpoints)
}

// C27c: InitFeatureImpl
val InitFeatureImpl : unit -> unit

function InitFeatureImpl () = {
    FeatureImpl[num_of_Feature(FEAT_AA32EL0)] = FEAT_AA32EL0_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_AA32EL1)] = FEAT_AA32EL1_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_AA32EL2)] = FEAT_AA32EL2_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_AA32EL3)] = FEAT_AA32EL3_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_AA64EL0)] = FEAT_AA64EL0_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_AA64EL1)] = FEAT_AA64EL1_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_AA64EL2)] = FEAT_AA64EL2_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_AA64EL3)] = FEAT_AA64EL3_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_EL0)] = FEAT_EL0_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_EL1)] = FEAT_EL1_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_EL2)] = FEAT_EL2_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_EL3)] = FEAT_EL3_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_AES)] = FEAT_AES_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_AdvSIMD)] = FEAT_AdvSIMD_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_CSV2_1p1)] = FEAT_CSV2_1p1_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_CSV2_1p2)] = FEAT_CSV2_1p2_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_CSV2_2)] = FEAT_CSV2_2_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_CSV2_3)] = FEAT_CSV2_3_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_DoubleLock)] = FEAT_DoubleLock_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_ETMv4)] = FEAT_ETMv4_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_ETMv4p1)] = FEAT_ETMv4p1_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_ETMv4p2)] = FEAT_ETMv4p2_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_ETMv4p3)] = FEAT_ETMv4p3_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_ETMv4p4)] = FEAT_ETMv4p4_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_ETMv4p5)] = FEAT_ETMv4p5_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_ETMv4p6)] = FEAT_ETMv4p6_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_ETS2)] = FEAT_ETS2_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_FP)] = FEAT_FP_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_GICv3)] = FEAT_GICv3_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_GICv3_LEGACY)] = FEAT_GICv3_LEGACY_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_GICv3_TDIR)] = FEAT_GICv3_TDIR_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_GICv3p1)] = FEAT_GICv3p1_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_GICv4)] = FEAT_GICv4_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_GICv4p1)] = FEAT_GICv4p1_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_IVIPT)] = FEAT_IVIPT_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_PCSRv8)] = FEAT_PCSRv8_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_PMULL)] = FEAT_PMULL_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_PMUv3)] = FEAT_PMUv3_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_PMUv3_EXT)] = FEAT_PMUv3_EXT_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_PMUv3_EXT32)] = FEAT_PMUv3_EXT32_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_SHA1)] = FEAT_SHA1_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_SHA256)] = FEAT_SHA256_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_TRC_EXT)] = FEAT_TRC_EXT_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_TRC_SR)] = FEAT_TRC_SR_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_nTLBPA)] = FEAT_nTLBPA_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_CRC32)] = FEAT_CRC32_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_Debugv8p1)] = FEAT_Debugv8p1_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_HAFDBS)] = FEAT_HAFDBS_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_HPDS)] = FEAT_HPDS_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_LOR)] = FEAT_LOR_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_LSE)] = FEAT_LSE_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_PAN)] = FEAT_PAN_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_PMUv3p1)] = FEAT_PMUv3p1_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_RDM)] = FEAT_RDM_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_VHE)] = FEAT_VHE_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_VMID16)] = FEAT_VMID16_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_AA32BF16)] = FEAT_AA32BF16_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_AA32HPD)] = FEAT_AA32HPD_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_AA32I8MM)] = FEAT_AA32I8MM_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_ASMv8p2)] = FEAT_ASMv8p2_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_DPB)] = FEAT_DPB_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_Debugv8p2)] = FEAT_Debugv8p2_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_EDHSR)] = FEAT_EDHSR_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_F32MM)] = FEAT_F32MM_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_F64MM)] = FEAT_F64MM_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_FP16)] = FEAT_FP16_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_HPDS2)] = FEAT_HPDS2_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_I8MM)] = FEAT_I8MM_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_IESB)] = FEAT_IESB_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_LPA)] = FEAT_LPA_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_LSMAOC)] = FEAT_LSMAOC_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_LVA)] = FEAT_LVA_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_MPAM)] = FEAT_MPAM_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_PAN2)] = FEAT_PAN2_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_PCSRv8p2)] = FEAT_PCSRv8p2_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_RAS)] = FEAT_RAS_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_SHA3)] = FEAT_SHA3_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_SHA512)] = FEAT_SHA512_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_SM3)] = FEAT_SM3_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_SM4)] = FEAT_SM4_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_SPE)] = FEAT_SPE_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_SVE)] = FEAT_SVE_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_TTCNP)] = FEAT_TTCNP_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_UAO)] = FEAT_UAO_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_VPIPT)] = FEAT_VPIPT_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_XNX)] = FEAT_XNX_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_CCIDX)] = FEAT_CCIDX_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_CONSTPACFIELD)] = FEAT_CONSTPACFIELD_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_EPAC)] = FEAT_EPAC_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_FCMA)] = FEAT_FCMA_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_FPAC)] = FEAT_FPAC_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_FPACCOMBINE)] = FEAT_FPACCOMBINE_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_JSCVT)] = FEAT_JSCVT_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_LRCPC)] = FEAT_LRCPC_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_NV)] = FEAT_NV_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_PACIMP)] = FEAT_PACIMP_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_PACQARMA3)] = FEAT_PACQARMA3_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_PACQARMA5)] = FEAT_PACQARMA5_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_PAuth)] = FEAT_PAuth_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_SPEv1p1)] = FEAT_SPEv1p1_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_AMUv1)] = FEAT_AMUv1_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_BBM)] = FEAT_BBM_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_CNTSC)] = FEAT_CNTSC_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_DIT)] = FEAT_DIT_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_Debugv8p4)] = FEAT_Debugv8p4_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_DotProd)] = FEAT_DotProd_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_DoubleFault)] = FEAT_DoubleFault_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_FHM)] = FEAT_FHM_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_FlagM)] = FEAT_FlagM_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_IDST)] = FEAT_IDST_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_LRCPC2)] = FEAT_LRCPC2_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_LSE2)] = FEAT_LSE2_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_NV2)] = FEAT_NV2_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_PMUv3p4)] = FEAT_PMUv3p4_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_RASSAv1p1)] = FEAT_RASSAv1p1_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_RASv1p1)] = FEAT_RASv1p1_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_S2FWB)] = FEAT_S2FWB_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_SEL2)] = FEAT_SEL2_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_TLBIOS)] = FEAT_TLBIOS_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_TLBIRANGE)] = FEAT_TLBIRANGE_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_TRF)] = FEAT_TRF_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_TTL)] = FEAT_TTL_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_TTST)] = FEAT_TTST_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_BTI)] = FEAT_BTI_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_CSV2)] = FEAT_CSV2_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_CSV3)] = FEAT_CSV3_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_DPB2)] = FEAT_DPB2_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_E0PD)] = FEAT_E0PD_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_EVT)] = FEAT_EVT_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_ExS)] = FEAT_ExS_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_FRINTTS)] = FEAT_FRINTTS_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_FlagM2)] = FEAT_FlagM2_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_GTG)] = FEAT_GTG_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_MTE)] = FEAT_MTE_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_MTE2)] = FEAT_MTE2_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_PMUv3p5)] = FEAT_PMUv3p5_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_RNG)] = FEAT_RNG_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_RNG_TRAP)] = FEAT_RNG_TRAP_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_SB)] = FEAT_SB_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_SPECRES)] = FEAT_SPECRES_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_SSBS)] = FEAT_SSBS_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_SSBS2)] = FEAT_SSBS2_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_AMUv1p1)] = FEAT_AMUv1p1_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_BF16)] = FEAT_BF16_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_DGH)] = FEAT_DGH_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_ECV)] = FEAT_ECV_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_FGT)] = FEAT_FGT_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_HPMN0)] = FEAT_HPMN0_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_MPAMv0p1)] = FEAT_MPAMv0p1_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_MPAMv1p1)] = FEAT_MPAMv1p1_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_MTPMU)] = FEAT_MTPMU_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_PAuth2)] = FEAT_PAuth2_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_TWED)] = FEAT_TWED_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_AFP)] = FEAT_AFP_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_EBF16)] = FEAT_EBF16_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_HCX)] = FEAT_HCX_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_LPA2)] = FEAT_LPA2_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_LS64)] = FEAT_LS64_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_LS64_ACCDATA)] = FEAT_LS64_ACCDATA_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_LS64_V)] = FEAT_LS64_V_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_MTE3)] = FEAT_MTE3_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_PAN3)] = FEAT_PAN3_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_PMUv3p7)] = FEAT_PMUv3p7_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_RPRES)] = FEAT_RPRES_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_SPEv1p2)] = FEAT_SPEv1p2_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_WFxT)] = FEAT_WFxT_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_XS)] = FEAT_XS_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_CMOW)] = FEAT_CMOW_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_Debugv8p8)] = FEAT_Debugv8p8_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_GICv3_NMI)] = FEAT_GICv3_NMI_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_HBC)] = FEAT_HBC_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_MOPS)] = FEAT_MOPS_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_NMI)] = FEAT_NMI_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_PMUv3_EXT64)] = FEAT_PMUv3_EXT64_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_PMUv3_TH)] = FEAT_PMUv3_TH_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_PMUv3p8)] = FEAT_PMUv3p8_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_SCTLR2)] = FEAT_SCTLR2_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_SPEv1p3)] = FEAT_SPEv1p3_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_TCR2)] = FEAT_TCR2_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_TIDCP1)] = FEAT_TIDCP1_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_ADERR)] = FEAT_ADERR_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_AIE)] = FEAT_AIE_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_ANERR)] = FEAT_ANERR_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_CLRBHB)] = FEAT_CLRBHB_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_CSSC)] = FEAT_CSSC_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_Debugv8p9)] = FEAT_Debugv8p9_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_DoubleFault2)] = FEAT_DoubleFault2_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_ECBHB)] = FEAT_ECBHB_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_FGT2)] = FEAT_FGT2_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_HAFT)] = FEAT_HAFT_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_LRCPC3)] = FEAT_LRCPC3_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_MTE4)] = FEAT_MTE4_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_MTE_ASYM_FAULT)] = FEAT_MTE_ASYM_FAULT_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_MTE_ASYNC)] = FEAT_MTE_ASYNC_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_MTE_CANONICAL_TAGS)] = FEAT_MTE_CANONICAL_TAGS_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_MTE_NO_ADDRESS_TAGS)] = FEAT_MTE_NO_ADDRESS_TAGS_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_MTE_PERM)] = FEAT_MTE_PERM_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_MTE_STORE_ONLY)] = FEAT_MTE_STORE_ONLY_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_MTE_TAGGED_FAR)] = FEAT_MTE_TAGGED_FAR_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_PCSRv8p9)] = FEAT_PCSRv8p9_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_PFAR)] = FEAT_PFAR_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_PMUv3_EDGE)] = FEAT_PMUv3_EDGE_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_PMUv3_ICNTR)] = FEAT_PMUv3_ICNTR_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_PMUv3_SS)] = FEAT_PMUv3_SS_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_PMUv3p9)] = FEAT_PMUv3p9_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_PRFMSLC)] = FEAT_PRFMSLC_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_RASSAv2)] = FEAT_RASSAv2_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_RASv2)] = FEAT_RASv2_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_RPRFM)] = FEAT_RPRFM_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_S1PIE)] = FEAT_S1PIE_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_S1POE)] = FEAT_S1POE_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_S2PIE)] = FEAT_S2PIE_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_S2POE)] = FEAT_S2POE_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_SPECRES2)] = FEAT_SPECRES2_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_SPE_CRR)] = FEAT_SPE_CRR_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_SPE_FDS)] = FEAT_SPE_FDS_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_SPEv1p4)] = FEAT_SPEv1p4_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_SPMU)] = FEAT_SPMU_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_THE)] = FEAT_THE_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_DoPD)] = FEAT_DoPD_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_ETE)] = FEAT_ETE_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_SVE2)] = FEAT_SVE2_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_SVE_AES)] = FEAT_SVE_AES_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_SVE_BitPerm)] = FEAT_SVE_BitPerm_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_SVE_PMULL128)] = FEAT_SVE_PMULL128_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_SVE_SHA3)] = FEAT_SVE_SHA3_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_SVE_SM4)] = FEAT_SVE_SM4_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_TME)] = FEAT_TME_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_TRBE)] = FEAT_TRBE_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_ETEv1p1)] = FEAT_ETEv1p1_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_BRBE)] = FEAT_BRBE_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_ETEv1p2)] = FEAT_ETEv1p2_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_RME)] = FEAT_RME_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_SME)] = FEAT_SME_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_SME_F64F64)] = FEAT_SME_F64F64_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_SME_FA64)] = FEAT_SME_FA64_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_SME_I16I64)] = FEAT_SME_I16I64_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_BRBEv1p1)] = FEAT_BRBEv1p1_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_MEC)] = FEAT_MEC_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_SME2)] = FEAT_SME2_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_ABLE)] = FEAT_ABLE_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_CHK)] = FEAT_CHK_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_D128)] = FEAT_D128_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_EBEP)] = FEAT_EBEP_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_ETEv1p3)] = FEAT_ETEv1p3_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_GCS)] = FEAT_GCS_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_ITE)] = FEAT_ITE_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_LSE128)] = FEAT_LSE128_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_LVA3)] = FEAT_LVA3_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_SEBEP)] = FEAT_SEBEP_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_SME2p1)] = FEAT_SME2p1_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_SME_F16F16)] = FEAT_SME_F16F16_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_SVE2p1)] = FEAT_SVE2p1_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_SVE_B16B16)] = FEAT_SVE_B16B16_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_SYSINSTR128)] = FEAT_SYSINSTR128_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_SYSREG128)] = FEAT_SYSREG128_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_TRBE_EXT)] = FEAT_TRBE_EXT_IMPLEMENTED;
    FeatureImpl[num_of_Feature(FEAT_TRBE_MPAM)] = FEAT_TRBE_MPAM_IMPLEMENTED;
    C27cEnsureDebugConfig();
    return()
}

// C40-CU-BOOL: preserve both Boolean outcomes, expose a direct semantic choice site.
val ConstrainUnpredictableBool : Unpredictable -> bool
function ConstrainUnpredictableBool which = {
    return(undefined : bool)
}

// C40: missing implementation-defined Boolean dispatch keys. Newly modeled
// capabilities draw once at canonical source initialization; profile may override.

val ImpDefBool : string -> bool
function ImpDefBool x = {
    if x == "ISV on second stage translation table walk" then {
        return(C40_IMPDEF_BOOL_0)
    } else if x == "Capture events are disabled" then {
        return(C40_IMPDEF_BOOL_1)
    } else if x == "filtering on Data Source [m] is supported" then {
        return(C40_IMPDEF_BOOL_2)
    } else if x == "ID_AA64ISAR2_EL1 trapped by HCR_EL2.TID3" then {
        return(C40_IMPDEF_BOOL_3)
    } else if x == "ID_AA64MMFR2_EL1 trapped by HCR_EL2.TID3" then {
        return(C40_IMPDEF_BOOL_4)
    } else if x == "ID_AA64MMFR3_EL1 trapped by HCR_EL2.TID3" then {
        return(C40_IMPDEF_BOOL_5)
    } else if x == "ID_AA64PFR2_EL1 trapped by HCR_EL2.TID3" then {
        return(C40_IMPDEF_BOOL_6)
    } else if x == "ID_DFR1 trapped by HCR_EL2.TID3" then {
        return(true)
    } else if x == "ID_ISAR6 trapped by HCR_EL2.TID3" then {
        return(true)
    } else if x == "ID_ISAR6 trapped by HCR.TID3" then {
        return(C40_IMPDEF_BOOL_9)
    } else if x == "ID_MMFR4 trapped by HCR_EL2.TID3" then {
        return(true)
    } else if x == "ID_MMFR4 trapped by HCR.TID3" then {
        return(C40_IMPDEF_BOOL_11)
    } else if x == "the PE resets into EL2 or EL3" then {
        return(EL2 == HighestEL() | EL3 == HighestEL())
    } else if x == "the PE resets into EL1" then {
        return(EL1 == HighestEL())
    } else if x == "the PE resets into EL2" then {
        return(EL2 == HighestEL())
    } else if x == "the PE resets into EL3" then {
        return(EL3 == HighestEL())
    } else if x == "IMPLEMENTED_ITD" then {
        return(true)
    } else if x == "IMPLEMENTED_CP15BEN" then {
        return(true)
    } else if x == "in a system that supports only a single Security state" then {
        return(false)
    } else if x == "access is Secure, in a system that supports two Security states" then {
        return(false)
    } else if x == "GICD_CTLR.DS==0, Secure access" then {
        return(false)
    } else if x == "Has FP16 extension" then {
        return(FEAT_FP16_IMPLEMENTED)
    } else if x == "Edge-triggered SError" then {
        return(false)
    } else if x == "AMEVCNTR1[m] is fixed" then {
        return(false)
    } else if x == "AMEVCNTR1_EL0[m] is fixed" then {
        return(false)
    } else if x == "Has LRCPC3 support" then {
        return(true)
    } else if x == "accessed from EL0" then {
        return(PSTATE.EL == EL0)
    } else if x == "Highest EL using AArch64" then {
        return(not_bool(__highest_el_aarch32))
    } else if x == "PE can reset into AArch64 state" then {
        return(true)
    } else if x == "PE can reset into AArch32 state" then {
        return(true)
    } else if x == "IMPLEMENTED_FPSCR.LEN,STRIDE as RAZ" then {
        return(false)
    } else if x == "System register access to the PE Trace Unit registers is implemented" then {
        return(true)
    } else if x == "AArch32 floating-point is implemented" then {
        return(true)
    } else if x == "the implementation includes a PMU event export bus" then {
        return(false)
    } else if x == "Edge-triggered SError" then {
        return(true)
    } else if x == "Support trapping of floating-point exceptions" then {
        return(true)
    } else if x == "IMPLEMENTED_trapping of floating-point exceptions" then {
        return(true)
    } else if x == "Has 16-bit VMID" then {
        return(FEAT_VMID16_IMPLEMENTED)
    } else if x == "DC_ZVA tag fault reported with lowest faulting address" then {
        return(true)
    } else if x == "When PoC is before any level of cache, data cache maintenance operations are NOP" then {
        return(false)
    } else if x == "DCIMVAC generates watchpoint" then {
        return(false)
    } else if x == "Trapped by MDCR_EL2.TDOSA" then {
        return(true)
    } else if x == "Trapped by MDCR_EL3.TDOSA" then {
        return(true)
    } else if x == "Trapped by HDCR.TDOSA" then {
        return(true)
    } else if x == "EL3 trap priority when SDD == '1'" then {
        return(false)
    } else if x == "Address Size Fault on LPA descriptor bits [15:12]" then {
        return(true)
    } else if x == "ID_MMFR5_EL1 trapped by HCR_EL2.TID3" then {
        return(true)
    } else if x == "ID_MMFR5 trapped by HCR.TID3" then {
        return(true)
    } else if x == "ID_MMFR5 trapped by HCR_EL2.TID3" then {
        return(true)
    } else if x == "Has Trace Architecture functionality" then {
        return(true)
    } else if x == "Reserved Control Space Supported" then {
        return(true)
    } else if x == "Reserved Control Space Traps Supported" then {
        return(true)
    } else if x == "Reserved Control Space EL0 Trapped" then {
        return(true)
    } else if x == "Illegal Execution State on return to AArch32" then {
        return(true)
    } else if x == "Floating-Point Traps Information" then {
        return(true)
    } else if x == "Condition valid for trapped T32" then {
        return(false)
    } else if x == "Translation fault on misprogrammed contiguous bit" then {
        return(false)
    } else if x == "Virtual SError syndrome valid" then {
        return(false)
    } else if x == "Have CRC extension" then {
        return(true)
    } else if x == "Report I-cache maintenance fault in IFSR" then {
        return(true)
    } else if x == "Permission fault on EL0 IC_IVAU execution" then {
        return(false)
    } else if x == "UNDEF unallocated CP15 access at EL0" then {
        return(true)
    } else if x == "Align PC on illegal exception return" then {
        return(true)
    } else if x == "EL from SPSR on illegal exception return" then {
        return(false)
    } else if x == "Has SHA1 Crypto instructions" then {
        return(FEAT_SHA1_IMPLEMENTED)
    } else if x == "Has SHA256 Crypto instructions" then {
        return(FEAT_SHA256_IMPLEMENTED)
    } else if x == "Has 128-bit form of PMULL instructions" then {
        return(FEAT_AES_IMPLEMENTED & FEAT_PMULL_IMPLEMENTED)
    } else if x == "vector instructions set TFV to 1" then {
        return(true)
    } else if x == "JOSCR UNDEFINED at EL0" then {
        return(true)
    } else if x == "JMCR UNDEFINED at EL0" then {
        return(true)
    } else if x == "JIDR UNDEFINED at EL0" then {
        return(true)
    } else if x == "Has accumulate FP16 product into FP32 extension" then {
        return(true)
    } else if x == "Has Dot Product extension" then {
        return(true)
    } else if x == "Has SHA512 Crypto instructions" then {
        return(FEAT_SHA512_IMPLEMENTED)
    } else if x == "Has SHA3 Crypto instructions" then {
        return(FEAT_SHA3_IMPLEMENTED)
    } else if x == "Has SM3 Crypto instructions" then {
        return(FEAT_SM3_IMPLEMENTED)
    } else if x == "Has SM4 Crypto instructions" then {
        return(FEAT_SM4_IMPLEMENTED)
    } else if x == "CPY* instructions use Option A" then {
        return(__cpy_mops_option_a_supported)
    } else if x == "CPYF* instructions use Option A" then {
        return(__cpyf_mops_option_a_supported)
    } else if x == "SET* instructions use Option A" then {
        return(__set_mops_option_a_supported)
    } else if x == "SETG* instructions use Option A" then {
        return(__setg_mops_option_a_supported)
    } else if x == "Has PMUv3 threshold extension" then {
        return(FEAT_PMUv3_TH_IMPLEMENTED)
    } else if x == "Has PMUv3 fixed-function instruction counter" then {
        return(true)
    } else if x == "Has Flag manipulate extension" then {
        return(false)
    } else if x == "Has Nested Virtualization" then {
        return(FEAT_NV_IMPLEMENTED)
    } else if x == "Has support for Enhanced Nested Virtualization" then {
        return(FEAT_NV2_IMPLEMENTED)
    } else if x == "BBM level 1 or 2 support nT bit causes Translation Fault" then {
        return(true)
    } else if x == "Apply effective shareability at stage 1" then {
        return(__apply_effective_shareability)
    } else if x == "Has MPAM extension" then {
        return(FEAT_MPAM_IMPLEMENTED)
    } else if x == "Has enhanced MPAMv0p1 extension" then {
        return(__mpam_major == 0b0000 & __mpam_frac == 0b0001)
    } else if x == "Has enhanced MPAMv1p1 extension" then {
        return(__mpam_major == 0b0001 & __mpam_frac == 0b0001)
    } else if x == "Has EMPAM SDEFLT" then {
        return(__empam_sdeflt_implemented)
    } else if x == "Has EMPAM FORCE_NS" then {
        return(__empam_force_ns_implemented)
    } else if x == "EMPAM FORCE_NS is RAO" then {
        return(__empam_force_ns_RAO)
    } else if x == "Has EMPAM TIDR" then {
        return(__empam_tidr_implemented)
    } else if x == "Has AArch32 hierarchical permission disables" then {
        return(FEAT_AA32HPD_IMPLEMENTED)
    } else if x == "Has enhanced PAC functionality" then {
        return(FEAT_EPAC_IMPLEMENTED)
    } else if x == "Has enhanced PAC 2 functionality" then {
        return(true)
    } else if x == "Has FPAC functionality" then {
        return(true)
    } else if x == "Has FPAC Combined functionality" then {
        return(true)
    } else if x == "Has MTE extension" then {
        return(UInt(__mte_implemented) == UInt(0b0001))
    } else if x == "Has MTE2 extension" then {
        return(UInt(__mte_implemented) == UInt(0b0010))
    } else if x == "Has MTE Asynchronous Faulting extension" then {
        return(FEAT_MTE4_IMPLEMENTED)
    } else if x == "Has Store-only Tag Checking support" then {
        return(FEAT_MTE_STORE_ONLY_IMPLEMENTED)
    } else if x == "Has CLRBHB instruction" then {
        return(FEAT_CLRBHB_IMPLEMENTED)
    } else if x == "SPE PAT for tag unchecked access zero" then {
        return(true)
    } else if x == "SPE non-tbi tag is zero" then {
        return(true)
    } else if x == "Has AArch64 DGH extension" then {
        return(true)
    } else if x == "Has Performance Monitors extension" then {
        return(true)
    } else if x == "Has RNG extension" then {
        return(FEAT_RNG_IMPLEMENTED)
    } else if x == "Has Small Translation Table extension" then {
        return(true)
    } else if x == "Secure-only implementation" then {
        return(true)
    } else if x == "Non-secure only implementation" then {
        return(false)
    } else if x == "OS Double Lock is implemented" then {
        return(false)
    } else if x == "Have Common Short Sequence Compression instructions extension" then {
        return(true)
    } else if x == "Have SVE ISA" then {
        return(true)
    } else if x == "Have SVE FP32 Matrix Multiply extension" then {
        return(true)
    } else if x == "Have SVE FP64 Matrix Multiply extension" then {
        return(true)
    } else if x == "Have SVE2 AES extension" then {
        return(true)
    } else if x == "Have SVE2 128 bit PMULL extension" then {
        return(true)
    } else if x == "Have SVE2 SHA3 extension" then {
        return(true)
    } else if x == "Have SVE2 SHA256 extension" then {
        return(true)
    } else if x == "Have SVE2 SHA512 extension" then {
        return(true)
    } else if x == "Have SVE2 SM4 extension" then {
        return(true)
    } else if x == "Have SVE2 SM3 extension" then {
        return(true)
    } else if x == "Have SVE2GF  extension" then {
        return(true)
    } else if x == "Have SVE2.1 extension" then {
        return(true)
    } else if x == "Have SME extension" then {
        return(FEAT_SME_IMPLEMENTED)
    } else if x == "SME only" then {
        return(__sme_only)
    } else if x == "Has SME priority control" then {
        return(__has_sme_priority_control)
    } else if x == "Have SME FA64 extension" then {
        return(FEAT_SME_FA64_IMPLEMENTED)
    } else if x == "No tag checking of SME LDR & STR instructions" then {
        return(false)
    } else if x == "Shared SMCU" then {
        return(true)
    } else if x == "MPAMSM_EL1 label precedence" then {
        return(true)
    } else if x == "Have EBF16 extension" then {
        return(true)
    } else if x == "Have SME2 extension" then {
        return(true)
    } else if x == "Have SME2.1 extension" then {
        return(true)
    } else if x == "Have SME2.1 half-precision floating-point instructions" then {
        return(true)
    } else if x == "Have non-widening BFloat16 instructions" then {
        return(true)
    } else if x == "Has Transactional Memory extension" then {
        return(true)
    } else if x == "Memory Region does not support Transactional access" then {
        return(false)
    } else if x == "Has AArch64 BFloat16 extension" then {
        return(true)
    } else if x == "Has TWED extension" then {
        return(true)
    } else if x == "Has AArch32 BFloat16 extension" then {
        return(true)
    } else if x == "Has AArch64 Int8 Mat Mul extension" then {
        return(true)
    } else if x == "Has AArch32 Int8 Mat Mul extension" then {
        return(true)
    } else if x == "ID_MMFR4_EL1 trapped by HCR_EL2.TID3" then {
        return(true)
    } else if x == "ID_ISAR6_EL1 trapped by HCR_EL2.TID3" then {
        return(true)
    } else if x == "ID_AA64MMFR4_EL1 trapped by HCR_EL2.TID3" then {
        return(true)
    } else if x == "ID_AA64SMFR0_EL1 trapped by HCR_EL2.TID3" then {
        return(true)
    } else if x == "Has Branch Record Buffer Extension" then {
        return(FEAT_BRBE_IMPLEMENTED)
    } else if x == "ISB generates Branch records" then {
        return(__isb_is_branch)
    } else if x == "Has BRBEv1p1 extension" then {
        return(FEAT_BRBEv1p1_IMPLEMENTED)
    } else if x == "ID_AA64ZFR0_EL1 trapped by HCR_EL2.TID3" then {
        return(true)
    } else if x == "ID_DFR1_EL1 trapped by HCR_EL2.TID3" then {
        return(true)
    } else if x == "ID_DFR1 trapped by HCR.TID3" then {
        return(true)
    } else if x == "ID_PFR2_EL1 trapped by HCR_EL2.TID3" then {
        return(true)
    } else if x == "Unallocated encodings trapped by HCR_EL2.TID3" then {
        return(true)
    } else if x == "Report abort using Long-descriptor format" then {
        return(true)
    } else if x == "Fault on TxSZ value above maximum" then {
        return(false)
    } else if x == "Fault on TxSZ value below minimum" then {
        return(false)
    } else if x == "Has 52-bit IPA and PA support" then {
        return(FEAT_LPA2_IMPLEMENTED)
    } else if x == "Has 56-bit PA support" then {
        return(FEAT_D128_IMPLEMENTED)
    } else if x == "Has 56-bit VA support" then {
        return(FEAT_LVA3_IMPLEMENTED)
    } else if x == "Has 128-bit Descriptor support" then {
        return(FEAT_D128_IMPLEMENTED)
    } else if x == "Has S1 Permission Indirection support" then {
        return(FEAT_S1PIE_IMPLEMENTED)
    } else if x == "Has S1 Permission Overlay support" then {
        return(FEAT_S1POE_IMPLEMENTED)
    } else if x == "Has S2 Permission Indirection support" then {
        return(FEAT_S2PIE_IMPLEMENTED)
    } else if x == "Has S2 Permission Overlay support" then {
        return(FEAT_S2POE_IMPLEMENTED)
    } else if x == "Has Translation Hardening Extension" then {
        return(FEAT_THE_IMPLEMENTED)
    } else if x == "Has LSE128" then {
        return(FEAT_LSE128_IMPLEMENTED)
    } else if x == "Has SysReg128" then {
        return(FEAT_SYSREG128_IMPLEMENTED)
    } else if x == "Has SysInstr128" then {
        return(FEAT_SYSINSTR128_IMPLEMENTED)
    } else if x == "Arch has TCR2" then {
        return(FEAT_TCR2_IMPLEMENTED)
    } else if x == "Arch has SCTLR2" then {
        return(FEAT_SCTLR2_IMPLEMENTED)
    } else if x == "Has 4K Translation Granule" then {
        return(true)
    } else if x == "Has 16K Translation Granule" then {
        return(true)
    } else if x == "Has 64K Translation Granule" then {
        return(true)
    } else if x == "Has Stage 2 4K Translation Granule" then {
        return(true)
    } else if x == "Has Stage 2 16K Translation Granule" then {
        return(true)
    } else if x == "Has Stage 2 64K Translation Granule" then {
        return(true)
    } else if x == "Has PAN3 extension" then {
        return(FEAT_PAN3_IMPLEMENTED)
    } else if x == "SCR_EL3.SIF affects EPAN" then {
        return(false)
    } else if x == "Has MTE3 extension" then {
        return(FEAT_MTE3_IMPLEMENTED)
    } else if x == "Has MTE Asymmetric Faults extension" then {
        return(FEAT_MTE4_IMPLEMENTED)
    } else if x == "Has MTE tag access permission extension" then {
        return(FEAT_MTE_PERM_IMPLEMENTED)
    } else if x == "Has Load Store 64-Byte instruction support" then {
        return(true)
    } else if x == "Memory location supports ST64B and LD64B" then {
        return(FEAT_LS64_IMPLEMENTED)
    } else if x == "Has Store 64-Byte with return instruction support" then {
        return(FEAT_LS64_V_IMPLEMENTED)
    } else if x == "Has Store 64-Byte EL0 with return instruction support" then {
        return(FEAT_LS64_ACCDATA_IMPLEMENTED)
    } else if x == "Has increased Reciprocal Estimate and Square Root Estimate precision support" then {
        return(__feat_rpres)
    } else if x == "Has SPEv1p1 extension" then {
        return(true)
    } else if x == "SPE SyncExternal as SError" then {
        return(false)
    } else if x == "SPE async External abort" then {
        return(false)
    } else if x == "Has Implicit Error Synchronization Barrier before Exception" then {
        return(false)
    } else if x == "SPE TTW fault External abort" then {
        return(true)
    } else if x == "Has SPEv1p2 extension" then {
        return(true)
    } else if x == "event [x] is not implemented, or filtering on event [x] is not supported" then {
        return(false)
    } else if x == "event 63 is not implemented, or filtering on event 63 is not supported" then {
        return(false)
    } else if x == "event 62 is not implemented, or filtering on event 62 is not supported" then {
        return(false)
    } else if x == "event 61 is not implemented, or filtering on event 61 is not supported" then {
        return(false)
    } else if x == "event 60 is not implemented, or filtering on event 60 is not supported" then {
        return(false)
    } else if x == "event 59 is not implemented, or filtering on event 59 is not supported" then {
        return(false)
    } else if x == "event 58 is not implemented, or filtering on event 58 is not supported" then {
        return(false)
    } else if x == "event 57 is not implemented, or filtering on event 57 is not supported" then {
        return(false)
    } else if x == "event 56 is not implemented, or filtering on event 56 is not supported" then {
        return(false)
    } else if x == "event 55 is not implemented, or filtering on event 55 is not supported" then {
        return(false)
    } else if x == "event 54 is not implemented, or filtering on event 54 is not supported" then {
        return(false)
    } else if x == "event 53 is not implemented, or filtering on event 53 is not supported" then {
        return(false)
    } else if x == "event 52 is not implemented, or filtering on event 52 is not supported" then {
        return(false)
    } else if x == "event 51 is not implemented, or filtering on event 51 is not supported" then {
        return(false)
    } else if x == "event 50 is not implemented, or filtering on event 50 is not supported" then {
        return(false)
    } else if x == "event 49 is not implemented, or filtering on event 49 is not supported" then {
        return(false)
    } else if x == "event 48 is not implemented, or filtering on event 48 is not supported" then {
        return(false)
    } else if x == "event 31 is not implemented, or filtering on event 31 is not supported" then {
        return(false)
    } else if x == "event 30 is not implemented, or filtering on event 30 is not supported" then {
        return(false)
    } else if x == "event 29 is not implemented, or filtering on event 29 is not supported" then {
        return(false)
    } else if x == "event 28 is not implemented, or filtering on event 28 is not supported" then {
        return(false)
    } else if x == "event 27 is not implemented, or filtering on event 27 is not supported" then {
        return(false)
    } else if x == "event 26 is not implemented, or filtering on event 26 is not supported" then {
        return(false)
    } else if x == "event 25 is not implemented, or filtering on event 25 is not supported" then {
        return(false)
    } else if x == "event 24 is not implemented, or filtering on event 24 is not supported" then {
        return(false)
    } else if x == "event 23 is not implemented, or filtering on event 23 is not supported" then {
        return(false)
    } else if x == "event 22 is not implemented, or filtering on event 22 is not supported" then {
        return(false)
    } else if x == "event 21 is not implemented, or filtering on event 21 is not supported" then {
        return(false)
    } else if x == "event 20 is not implemented, or filtering on event 20 is not supported" then {
        return(false)
    } else if x == "event 19 is not implemented, or filtering on event 19 is not supported" then {
        return(false)
    } else if x == "event 18 is not implemented, or filtering on event 18 is not supported" then {
        return(false)
    } else if x == "event 17 is not implemented, or filtering on event 17 is not supported" then {
        return(false)
    } else if x == "event 16 is not implemented, or filtering on event 16 is not supported" then {
        return(false)
    } else if x == "event 15 is not implemented, or filtering on event 15 is not supported" then {
        return(false)
    } else if x == "event 14 is not implemented, or filtering on event 14 is not supported" then {
        return(false)
    } else if x == "event 13 is not implemented, or filtering on event 13 is not supported" then {
        return(false)
    } else if x == "event 12 is not implemented, or filtering on event 12 is not supported" then {
        return(false)
    } else if x == "SPE get prev br if not br" then {
        return(false)
    } else if x == "SPE prev br on eret" then {
        return(false)
    } else if x == "SPE prev br on isb" then {
        return(false)
    } else if x == "SPE prev br on exception" then {
        return(false)
    } else if x == "SPE 16bit counters" then {
        return(HaveStatisticalProfilingv1p2())
    } else if x == "filtering on event 2 is optionally supported" then {
        return(true)
    } else if x == "filtering on event 4 is optionally supported" then {
        return(true)
    } else if x == "filtering on event 8 is optionally supported" then {
        return(true)
    } else if x == "filtering on event 9 is optionally supported" then {
        return(true)
    } else if x == "filtering on event 10 is optionally supported" then {
        return(true)
    } else if x == "event 8 is implemented" then {
        return(true)
    } else if x == "event 9 is implemented" then {
        return(true)
    } else if x == "event 10 is implemented" then {
        return(true)
    } else if x == "event 19 is implemented" then {
        return(true)
    } else if x == "event 20 is implemented" then {
        return(true)
    } else if x == "event 21 is implemented" then {
        return(true)
    } else if x == "event 22 is implemented" then {
        return(true)
    } else if x == "event 23 is implemented" then {
        return(true)
    } else if x == "Has SPEv1p4 extension" then {
        return(true)
    } else if x == "Has SPE_FDS extension" then {
        return(true)
    } else if x == "Has RME extension" then {
        return(FEAT_RME_IMPLEMENTED)
    } else if x == "GPC Fault on DC operations" then {
        return(true)
    } else if x == "Realm EL2&0 regime affects EPAN" then {
        return(false)
    } else if x == "Has feature WFxT" then {
        return(FEAT_WFxT_IMPLEMENTED)
    } else if x == "Has large 52-bit PA/IPA support" then {
        return(true)
    } else if x == "Has Enhanced Counter Virtualization extension" then {
        return(true)
    } else if x == "Has large 52-bit VA support" then {
        return(true)
    } else if x == "the PE supports sampling of speculative instructions" then {
        return(true)
    } else if x == "Debug has Software Lock" then {
        return(not_bool(HasArchVersion(v8Ap4)))
    } else if x == "External abort signaled in-band synchronously" then {
        return(true)
    } else if x == "PMU has Software Lock" then {
        return(false)
    } else if x == "CTI has Software Lock" then {
        return(false)
    } else if x == "Has PAC QARMA3 functionality" then {
        return(FEAT_PACQARMA3_IMPLEMENTED)
    } else if x == "Has PAC QARMA5 functionality" then {
        return(FEAT_PACQARMA5_IMPLEMENTED)
    } else if x == "Has PAC IMP functionality" then {
        return(not_bool(FEAT_PACQARMA3_IMPLEMENTED | FEAT_PACQARMA5_IMPLEMENTED))
    } else if x == "Has PAC QARMA3 Auth functionality" then {
        return(FEAT_PACQARMA3_IMPLEMENTED)
    } else if x == "Has PAC QARMA3 Generic functionality" then {
        return(FEAT_PACQARMA3_IMPLEMENTED)
    } else if x == "Has PAC QARMA5 Auth functionality" then {
        return(FEAT_PACQARMA5_IMPLEMENTED)
    } else if x == "Has PAC QARMA5 Generic functionality" then {
        return(FEAT_PACQARMA5_IMPLEMENTED)
    } else if x == "Has PAC IMPDEF Auth functionality" then {
        return(FEAT_PACIMP_IMPLEMENTED)
    } else if x == "Has PAC IMPDEF Generic functionality" then {
        return(FEAT_PACIMP_IMPLEMENTED)
    } else if x == "Bit 55 determines the size of the PAC field" then {
        return(FEAT_CONSTPACFIELD_IMPLEMENTED)
    } else if x == "FEAT_LSE2: access is atomic" then {
        return(false)
    } else if x == "Has Generic Counter Scaling support" then {
        return(FEAT_CNTSC_IMPLEMENTED)
    } else if x == "No tag checking of SIMD&FP loads and stores in Streaming SVE mode" then {
        return(false)
    } else if x == "No tag checking of ZA loads and stores" then {
        return(false)
    } else if x == "Has MTE4 extension" then {
        return(FEAT_MTE4_IMPLEMENTED)
    } else if x == "Has Canonical Tag Checking support" then {
        return(FEAT_MTE_CANONICAL_TAGS_IMPLEMENTED)
    } else if x == "G1 activity monitor is implemented for counter 0" then {
        return(true)
    } else if x == "G1 activity monitor is implemented for counter 1" then {
        return(true)
    } else if x == "G1 activity monitor is implemented for counter 2" then {
        return(true)
    } else if x == "G1 activity monitor is implemented for counter 3" then {
        return(true)
    } else if x == "G1 activity monitor is implemented for counter 4" then {
        return(true)
    } else if x == "G1 activity monitor is implemented for counter 5" then {
        return(true)
    } else if x == "G1 activity monitor is implemented for counter 6" then {
        return(true)
    } else if x == "G1 activity monitor is implemented for counter 7" then {
        return(true)
    } else if x == "G1 activity monitor is implemented for counter 8" then {
        return(true)
    } else if x == "G1 activity monitor is implemented for counter 9" then {
        return(true)
    } else if x == "G1 activity monitor is implemented for counter 10" then {
        return(true)
    } else if x == "G1 activity monitor is implemented for counter 11" then {
        return(true)
    } else if x == "G1 activity monitor is implemented for counter 12" then {
        return(true)
    } else if x == "G1 activity monitor is implemented for counter 13" then {
        return(true)
    } else if x == "G1 activity monitor is implemented for counter 14" then {
        return(true)
    } else if x == "G1 activity monitor is implemented for counter 15" then {
        return(true)
    } else if x == "G1 activity monitor offset is implemented for counter 0" then {
        return(true)
    } else if x == "G1 activity monitor offset is implemented for counter 1" then {
        return(true)
    } else if x == "G1 activity monitor offset is implemented for counter 2" then {
        return(true)
    } else if x == "G1 activity monitor offset is implemented for counter 3" then {
        return(true)
    } else if x == "G1 activity monitor offset is implemented for counter 4" then {
        return(true)
    } else if x == "G1 activity monitor offset is implemented for counter 5" then {
        return(true)
    } else if x == "G1 activity monitor offset is implemented for counter 6" then {
        return(true)
    } else if x == "G1 activity monitor offset is implemented for counter 7" then {
        return(true)
    } else if x == "G1 activity monitor offset is implemented for counter 8" then {
        return(true)
    } else if x == "G1 activity monitor offset is implemented for counter 9" then {
        return(true)
    } else if x == "G1 activity monitor offset is implemented for counter 10" then {
        return(true)
    } else if x == "G1 activity monitor offset is implemented for counter 11" then {
        return(true)
    } else if x == "G1 activity monitor offset is implemented for counter 12" then {
        return(true)
    } else if x == "G1 activity monitor offset is implemented for counter 13" then {
        return(true)
    } else if x == "G1 activity monitor offset is implemented for counter 14" then {
        return(true)
    } else if x == "G1 activity monitor offset is implemented for counter 15" then {
        return(true)
    } else if x == "No fault generated for DC operations if PoC is before any level of cache" then {
        return(false)
    } else if x == "No fault generated for DC operations if PoU is before any level of cache" then {
        return(false)
    } else if x == "Generate access flag fault on IC/DC operations" then {
        return(true)
    } else if x == "Generate translation fault on IC operations" then {
        return(true)
    } else if x == "Generate access flag fault on IC operations" then {
        return(true)
    } else if x == "Generate address size fault on IC operations" then {
        return(true)
    } else if x == "IC_IVAU generates Permission fault at EL0 without read permission" then {
        return(true)
    } else if x == "Instruction Cache needs translation" then {
        return(true)
    } else if x == "reset into AArch32" then {
        return(false)
    } else if x == "Memory system does not supports PoP" then {
        return(false)
    } else if x == "Memory system does not supports PoDP" then {
        return(false)
    } else if x == "Arch has AIE" then {
        return(true)
    } else if x == "read" then {
        return(true)
    } else if x == "written" then {
        return(true)
    } else if x == "PFAR_ELx is valid" then {
        return(true)
    } else if x == "Apply granule protection check on DC to PoE" then {
        return(false)
    } else if x == "IMPLEMENTED_trapping of Input Denormal floating-point exceptions" then {
        return(true)
    } else if x == "IMPLEMENTED_trapping of Inexact floating-point exceptions" then {
        return(true)
    } else if x == "IMPLEMENTED_trapping of Underflow floating-point exceptions" then {
        return(true)
    } else if x == "IMPLEMENTED_trapping of Overflow floating-point exceptions" then {
        return(true)
    } else if x == "IMPLEMENTED_trapping of Divide by Zero floating-point exceptions" then {
        return(true)
    } else if x == "IMPLEMENTED_trapping of Invalid Operation floating-point exceptions" then {
        return(true)
    } else {
        println((x ++ "is an unrecognized IMPLEMENTATION_DEFINED boolean"));
        assert(false);
        return(undefined : bool)
    }
}

val C40InitRawRegression : unit -> unit
function C40InitRawRegression () = {
    NUM_BREAKPOINTS = negate(1);
    NUM_WATCHPOINTS = negate(1);
    __num_ctx_breakpoints = negate(1);
    InitFeatureImpl();
    assert(NUM_BREAKPOINTS >= 2);
    assert(NUM_WATCHPOINTS >= 2);
    assert(__num_ctx_breakpoints >= 1 & __num_ctx_breakpoints <= NUM_BREAKPOINTS);
    return()
}
