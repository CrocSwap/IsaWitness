/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
import all IsaWitness.Std.Cycle.Proof.S3SysTimerCntpTvalRead
import all IsaWitness.Std.Cycle.Proof.S3SysTimerCntpTvalWr
import all IsaWitness.Std.Cycle.Proof.S3SysDbgBcrRdA
import all IsaWitness.Std.Cycle.Proof.S3SysDbgBcrRdB
import all IsaWitness.Std.Cycle.Proof.S3SysTfsrWr
import all IsaWitness.Std.Cycle.Proof.S3SysTpidrWr
import all IsaWitness.Std.Cycle.Proof.S3SysScxtWr
import all IsaWitness.Std.Cycle.Proof.S3SysDbgDtrTxWr
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.W5AMU
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.Leaves.L_gpr_c0013
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.Leaves.L_gpr_c0031
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.Leaves.L_pl1_c0546
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.Leaves.L_pl1_c0548
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemEl0UndefinedRead09
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Closed
public import IsaWitness.Std.Cycle.Proof.S3SysPorRoot
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.DbgdtrWTdcc
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.OkSWrappers
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.Leaves.L_ct1_9bb297
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.Leaves.L_t33_c0004
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.Leaves.L_t33_c0006
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.Leaves.L_t33_c0008
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.W6DebugReads
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.W7Cval
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.W7Flags
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.W7Fp
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.W7PState
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.W7Pmu
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.W7PmuAt
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.W7PorRd
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.W7Read6
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.W7Read8
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.W7ReadPCT
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.W7SvcrRead
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.W7SvcrWrite
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.W7Write4
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.W7Write6
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.W7WriteCVP
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.W7WriteCVV
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.W7WriteTV
import all IsaWitness.Std.Cycle.Proof.S3SysRegDispatchV2
import all IsaWitness.Std.Cycle.Proof.S3SysRegClose
import all IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.AutoGen

/-!
# DISPRES W11 open-handler instantiation

`OpenRootsPt` from the owners' per-handler lemmas on main. Each handler is discharged by the first owner lemma
that applies with the context facts (`apply L <;> assumption`); the handlers with no usable owner lemma yet are the fields of
`RootsOpen`. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof.SysGen

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- The open handlers with no usable owner lemma yet. -/
structure RootsOpen (W : Footprint) (sX : IsaWitness.Std.State) : Prop where
  r_PMEVTYPER_EL0_SysRegRead_c20edd6d6b9803a3 : SysGen.RootOK W sX PMEVTYPER_EL0_SysRegRead_c20edd6d6b9803a3
  r_PMEVTYPER_EL0_SysRegRead_b0eea7edf1a1fecf : SysGen.RootOK W sX PMEVTYPER_EL0_SysRegRead_b0eea7edf1a1fecf
  r_DBGBVR_EL1_SysRegRead_ab88cca85ec0eca9 : SysGen.RootOK W sX DBGBVR_EL1_SysRegRead_ab88cca85ec0eca9
  r_DBGWVR_EL1_SysRegRead_6c69a5a56e08fe81 : SysGen.RootOK W sX DBGWVR_EL1_SysRegRead_6c69a5a56e08fe81
  r_DBGWVR_EL1_SysRegRead_395e92ea6cb1cbd3 : SysGen.RootOK W sX DBGWVR_EL1_SysRegRead_395e92ea6cb1cbd3
  r_DBGBCR_EL1_SysRegWrite_6dec972069cd8973 : SysGen.RootOK W sX DBGBCR_EL1_SysRegWrite_6dec972069cd8973
  r_DBGBVR_EL1_SysRegWrite_852dfd64d8177f24 : SysGen.RootOK W sX DBGBVR_EL1_SysRegWrite_852dfd64d8177f24
  r_DBGBVR_EL1_SysRegWrite_55cdacc69a298806 : SysGen.RootOK W sX DBGBVR_EL1_SysRegWrite_55cdacc69a298806

abbrev RootsOpenPt : Prop := ∀ {W : Footprint} {sX : IsaWitness.Std.State}, DispPt W sX → RootsOpen W sX

set_option maxHeartbeats 4000000 in
theorem openRootsPt_of_open (h : RootsOpenPt) : OpenRootsPt := by
  intro W sX P
  have hC := P.gap; have hFp := P.fp; have hd := P.wd; have ha64 := P.a64; have hS := P.spm; have hpmu := P.pmuSw
  have htdcc := P.tdcc; have hpie := P.noPie; have hpoe := P.noPoe
  have ctx : SysGen.SysRegCtx W sX := SysGen.sysRegCtx_of_gapCtx hC hFp hd ha64 hS
  have hT := ctx.t3; have hP := ctx.perf
  have hTd : SysGen.TdccOnAt W sX := tdccOnAt_of_atom hC htdcc
  have o := h P
  refine SysGen.openRootsOK_of_roots ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- h0 FPSR_SysRegRead_f0c8f9b942affbc0
    first | (apply okT.ArmFull.Functions.FPSR_SysRegRead_f0c8f9b942affbc0 <;> assumption)
  · exact TimerRoots.cntpTvalRead_rootOK hFp ha64
  · -- h2 FPCR_SysRegRead_48b824e8174adfc0
    first | (apply okT.ArmFull.Functions.FPCR_SysRegRead_48b824e8174adfc0 <;> assumption)
  · -- h3 CNTHVS_CTL_EL2_SysRegRead_1d2ef372c8b0dab1
    first | (apply okT.ArmFull.Functions.CNTHVS_CTL_EL2_SysRegRead_1d2ef372c8b0dab1 <;> assumption)
  · -- h4 CNTHV_CVAL_EL2_SysRegRead_aa1abdb084701418
    first | (apply okT.ArmFull.Functions.CNTHV_CVAL_EL2_SysRegRead_aa1abdb084701418 <;> assumption) | (apply rootOK_CNTHV_CVAL_EL2_SysRegRead_aa1abdb084701418 <;> assumption)
  · exact DbgBcrRootsA.dbgbcrReadA_rootOK hFp ha64 ctx.dbg ctx.dbgW
  · exact DbgBcrRootsB.dbgbcrReadB_rootOK hFp ha64 ctx.dbg ctx.dbgW
  · -- h7 CNTHV_TVAL_EL2_SysRegRead_131a29f8b5d31ce1
    first | (apply okT.ArmFull.Functions.CNTHV_TVAL_EL2_SysRegRead_131a29f8b5d31ce1 <;> assumption)
  · -- h8 SVCR_SysRegRead_bfac8039b65bb2b5
    first | (apply okSv.ArmFull.Functions.SVCR_SysRegRead_bfac8039b65bb2b5 <;> assumption)
  · -- h9 DBGDTRRX_EL0_SysRegRead_54d73d4619fa5dbf
    first | (apply okT_DBGDTRRX_EL0_SysRegRead_54d73d4619fa5dbf <;> assumption)
  · -- h10 DCZID_EL0_SysRegRead_9bb2971f34b1558f
    first | (apply rootOK_DCZID_EL0_SysRegRead_9bb2971f34b1558f <;> assumption) | (apply rootOKT_DCZID_EL0_SysRegRead_9bb2971f34b1558f <;> assumption)
  · intro el op0 op1 crn op2 crm t ht
    exact g_post (fun _ h => le_execW h) (okS.ArmFull.Functions.PMEVTYPER_EL0_SysRegRead_b63b7d8fea5e18df W sX hFp ha64 hd (by simp) hT hP el op0 op1 crn op2 crm t ht)
  · intro el op0 op1 crn op2 crm t ht
    exact g_post (fun _ h => le_execW h) (okS.ArmFull.Functions.PMEVTYPER_EL0_SysRegRead_b777b07a1ab3a531 W sX hFp ha64 hd (by simp) hT hP el op0 op1 crn op2 crm t ht)
  · -- h13 CNTPCT_EL0_SysRegRead_30a0e264d583fe56
    first | (apply okTimer.ArmFull.Functions.CNTPCT_EL0_SysRegRead_30a0e264d583fe56 <;> assumption) | (apply okTimer.ArmFull.Functions.CNTPCT_EL0_SysRegRead_30a0e264d583fe56 <;> assumption)
  · exact o.r_PMEVTYPER_EL0_SysRegRead_c20edd6d6b9803a3
  · exact o.r_PMEVTYPER_EL0_SysRegRead_b0eea7edf1a1fecf
  · -- h16 DBGDTR_EL0_SysRegRead_59f5860954a90673
    first | (apply okT_DBGDTR_EL0_SysRegRead_59f5860954a90673 <;> assumption)
  · -- h17 POR_EL0_SysRegRead_b50bc065c1491be2
    first | (apply okT.ArmFull.Functions.POR_EL0_SysRegRead_b50bc065c1491be2 <;> assumption) | (apply rootOK_POR_EL0_SysRegRead_b50bc065c1491be2 <;> assumption)
  · -- h18 CNTPCT_EL0_SysRegRead_30a0e264d583fe56
    first | (apply okTimer.ArmFull.Functions.CNTPCT_EL0_SysRegRead_30a0e264d583fe56 <;> assumption) | (apply okTimer.ArmFull.Functions.CNTPCT_EL0_SysRegRead_30a0e264d583fe56 <;> assumption)
  · exact okT_AMEVCNTR1_EL0_SysRegRead_270554ed1cad7329 W sX hFp ha64 hd hT
  · exact okT_AMEVCNTR1_EL0_SysRegRead_c7849b6a9ce28268 W sX hFp ha64 hd hT
  · exact o.r_DBGBVR_EL1_SysRegRead_ab88cca85ec0eca9
  · exact o.r_DBGWVR_EL1_SysRegRead_6c69a5a56e08fe81
  · exact o.r_DBGWVR_EL1_SysRegRead_395e92ea6cb1cbd3
  · exact okT_AMEVCNTR1_EL0_SysRegRead_55e8473fc6bbc0d9 W sX hFp ha64 hd hT
  · exact okT_AMEVCNTR1_EL0_SysRegRead_9f7317df01644a85 W sX hFp ha64 hd hT
  · exact okT_AMEVCNTR1_EL0_SysRegRead_be6aed1af9b22a58 W sX hFp ha64 hd hT
  · exact okT_AMEVCNTR1_EL0_SysRegRead_fb04d104547be6cf W sX hFp ha64 hd hT
  · exact okT_AMEVCNTR1_EL0_SysRegRead_11d34f68d6780256 W sX hFp ha64 hd hT
  · exact okT_AMEVCNTR1_EL0_SysRegRead_8db93fe7c2515bf5 W sX hFp ha64 hd hT
  · exact okT_AMEVCNTR1_EL0_SysRegRead_7638ccb047de09f8 W sX hFp ha64 hd hT
  · exact okT_AMEVTYPER1_EL0_SysRegRead_378b824787ad2fa8 W sX hFp ha64 hd hT
  · exact okT_AMEVTYPER1_EL0_SysRegRead_ace2a16645ca5a01 W sX hFp ha64 hd hT
  · exact okT_AMEVTYPER1_EL0_SysRegRead_9fc9c2c315f2eddc W sX hFp ha64 hd hT
  · exact okT_AMEVTYPER1_EL0_SysRegRead_130fc21a65e30919 W sX hFp ha64 hd hT
  · exact okT.ArmFull.Functions.AMEVCNTR1_EL0_SysRegRead_34297951a57ea0ef W sX hFp ha64 hd (by simp) hT
  · exact okT.ArmFull.Functions.AMEVTYPER1_EL0_SysRegRead_b5481b68c98a55a0 W sX hFp ha64 hd (by simp) hT
  · intro el op0 op1 crn op2 crm t ht s hs
    rw [Decode.SystemEl0Undefined.BRBINF_EL1_SysRegRead_6c58e23173be8c63_el0 el op0 op1 crn op2 crm t s (((cycleExecReady_iff s).1 hs.1.1.1).1.user.el0)]
    exact ⟨by simp [AllowedExc, IsUNDEFINED], by simpa [IsExceptionTaken] using hs.1.1⟩
  · -- h38 CNTHPS_CTL_EL2_SysRegWrite_409af44f6007e1b5
    first | (apply okT.ArmFull.Functions.CNTHPS_CTL_EL2_SysRegWrite_409af44f6007e1b5 <;> assumption) | (apply okTimer.ArmFull.Functions.CNTHPS_CTL_EL2_SysRegWrite_409af44f6007e1b5 <;> assumption)
  · -- h39 FPSR_SysRegWrite_d0a803d1b7d0c76d
    first | (apply okT.ArmFull.Functions.FPSR_SysRegWrite_d0a803d1b7d0c76d <;> assumption)
  · exact TimerRootsW1.cntpTvalWrite_rootOK hFp ha64
  · -- h41 FPCR_SysRegWrite_b4b7f4f4f63e39e4
    first | (apply okT.ArmFull.Functions.FPCR_SysRegWrite_b4b7f4f4f63e39e4 <;> assumption)
  · -- h42 CNTHVS_CTL_EL2_SysRegWrite_e967874807c6082c
    first | (apply okT.ArmFull.Functions.CNTHVS_CTL_EL2_SysRegWrite_e967874807c6082c <;> assumption) | (apply okTimer.ArmFull.Functions.CNTHVS_CTL_EL2_SysRegWrite_e967874807c6082c <;> assumption)
  · -- h43 CNTHV_CVAL_EL2_SysRegWrite_16bd78456d53d9ab
    first | (apply okTimer.ArmFull.Functions.CNTHV_CVAL_EL2_SysRegWrite_16bd78456d53d9ab <;> assumption)
  · -- h44 DAIF_SysRegWrite_523f21b562245414
    first | (apply okT.ArmFull.Functions.DAIF_SysRegWrite_523f21b562245414 <;> assumption)
  · exact o.r_DBGBCR_EL1_SysRegWrite_6dec972069cd8973
  · -- h46 CNTHV_TVAL_EL2_SysRegWrite_b6bfac5d17f766fc
    first | (apply okT.ArmFull.Functions.CNTHV_TVAL_EL2_SysRegWrite_b6bfac5d17f766fc <;> assumption) | (apply okTimer.ArmFull.Functions.CNTHV_TVAL_EL2_SysRegWrite_b6bfac5d17f766fc <;> assumption)
  · -- h47 CNTHP_CVAL_EL2_SysRegWrite_ead9355a45d8e73b
    first | (apply okTimer.ArmFull.Functions.CNTHP_CVAL_EL2_SysRegWrite_ead9355a45d8e73b <;> assumption)
  · -- h48 NZCV_SysRegWrite_a24ec14709a57410
    first | (apply okT.ArmFull.Functions.NZCV_SysRegWrite_a24ec14709a57410 <;> assumption)
  · -- h49 SVCR_SysRegWrite_6af153139ced98f4
    first | (apply okSv.ArmFull.Functions.SVCR_SysRegWrite_6af153139ced98f4 <;> assumption)
  · exact TimerRootsDT.dbgdtrtxWrite_rootOK hFp ha64 hT
  · -- h51 PMSWINC_EL0_SysRegWrite_47242e8bf7a2ab9a
    first | (apply okSw.ArmFull.Functions.PMSWINC_EL0_SysRegWrite_47242e8bf7a2ab9a <;> assumption) | (apply okSwAt.ArmFull.Functions.PMSWINC_EL0_SysRegWrite_47242e8bf7a2ab9a <;> assumption)
  · intro el op0 op1 crn op2 crm t ht
    exact g_post (fun _ h => le_execW h) (okS.ArmFull.Functions.PMEVTYPER_EL0_SysRegWrite_103d29a45c9a97d5 W sX hFp ha64 hd (by simp) hT hP el op0 op1 crn op2 crm t ht)
  · -- h53 SSBS_SysRegWrite_9913e9eaee3498e8
    first | (apply okPState.ArmFull.Functions.SSBS_SysRegWrite_9913e9eaee3498e8 <;> assumption)
  · exact ScxtRoots.scxtnumWrite_rootOK hFp ha64 hT
  · -- h55 DBGDTR_EL0_SysRegWrite_a660c15660434176
    first | (apply rootOK_tdcc_DBGDTR_EL0_SysRegWrite_a660c15660434176 <;> assumption)
  · -- h56 POR_EL0_SysRegWrite_ebaa371431c9b104
    first | (apply okT.ArmFull.Functions.POR_EL0_SysRegWrite_ebaa371431c9b104 <;> assumption)
  · -- h57 DIT_SysRegWrite_cb82290c1722296d
    first | (apply okPState.ArmFull.Functions.DIT_SysRegWrite_cb82290c1722296d <;> assumption)
  · exact TpidrRoots.tpidrWrite_rootOK hFp ha64 hT
  · -- h59 TCO_SysRegWrite_ad1525aaa3fbe60d
    first | (apply okPState.ArmFull.Functions.TCO_SysRegWrite_ad1525aaa3fbe60d <;> assumption)
  · exact o.r_DBGBVR_EL1_SysRegWrite_852dfd64d8177f24
  · exact o.r_DBGBVR_EL1_SysRegWrite_55cdacc69a298806
  · exact TfsrRoots.tfsrWrite_rootOK hFp ha64 hT

end

end IsaWitness.Std.Cycle.Proof
