/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.SveFetchBacking
public import IsaWitness.Std.Cycle.Proof.S3ReadyExec
import all IsaWitness.Std.Cycle.Proof.S3ReadyExec
import all IsaWitness.Std.Cycle.Proof.S3Parts
import all IsaWitness.Std.Cycle.Proof.S3ReachExecInv
import all IsaWitness.Std.Cycle.Proof.PilotAddImm
import all IsaWitness.Std.Cycle.Proof.S3Slice
import all IsaWitness.Std.Cycle.Proof.S3MemStateFacts
import all IsaWitness.Std.Cycle.Proof.S3Prefix
import all IsaWitness.Std.UserView.Cycle.Internal.CyclePrefix
import all IsaWitness.Std.Cycle.DataMemory
import all IsaWitness.Std.UserView.Fetch.Internal.ArchFactsProof.C2a
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.UserView.CycleExecuteFrames
open IsaWitness.Std.Kit.Closure.WKeep (W)
open IsaWitness.Std.Cycle.Proof
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxHeartbeats 2200000
public section

theorem sve_memPremises_reachExec {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) {sF sX : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (hReach : ReachExec s sF sX drawn w) (hM : Mem.Store.MemPremises s) : Mem.Store.MemPremises sX := by
  obtain ⟨frame, _⟩ := sve_reachExec_execInv_base H hReach
  have hstep := frame.1.1.1
  obtain ⟨-, -, -, hFIX⟩ := sve_reachExec_execInv H hReach
  have hfeat : ∀ f, featureAt sX.regs f = featureAt s.regs f := fun f => by simp [featureAt, hFIX]
  obtain ⟨s4, hRF, hFetch, hMid⟩ := hReach
  obtain ⟨-, -, -, -, -, -, hCfg4, -⟩ := sve_s4_chain s c acc H H.hnoReset s4 drawn hRF
  obtain ⟨_, _, hRegsF, hStepF, -⟩ := sve_fetchInstr_ok_facts s c acc H H.hnoReset H.noResidual
    H.hnoIllegal H.syncCfg H.nonSecure s4 drawn hRF _ sF hFetch
  have hCfgX : ∀ va, Translate.cfgAt sX va = Translate.cfgAt s va := fun va =>
    (ArchFacts.cfgAtControlLocal sF sX va (agree_transCtl_userMid sF sX w hStepF hMid)).trans
      ((ArchFacts.cfgAtControlLocal s4 sF va (by rw [hRegsF]; exact agree_transCtl_fetchRegs s4)).trans (hCfg4 va))
  have hb64 : ∀ k : Bank_BitVec_64, k ≠ .PMCCNTR_EL0 → k ≠ .PMOVSCLR_EL0 → k ≠ .PMOVSSET_EL0 →
      k ≠ .PMICNTR_EL0 → k ≠ .SPESampleEvents → sX.regs.bank_BitVec_64 k = s.regs.bank_BitVec_64 k := by
    intro k h1 h2 h3 h4 h5
    have e := userMid_stable (setupStable_b64 k h1 h2 h3 h4 h5) sF .__A64 w hStepF hMid
    rw [hRegsF] at e
    exact (e.trans ((setupStable_b64 k h1 h2 h3 h4 h5).fetch s4 _)).trans (sve_s4_b64_eq H hRF k)
  have e1 := hb64 .SCTLR_EL1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e2 := hb64 .SCTLR_EL2 (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨c0, hc0⟩ := Option.isSome_iff_exists.mp (H.hdataBacked.cfg 0#64)
  obtain ⟨_, hFs⟩ := Translate.Proof.cfgAt_facts hc0
  obtain ⟨_, hFX⟩ := Translate.Proof.cfgAt_facts ((hCfgX 0#64).trans hc0)
  have hAs := hM.noAlignCheck
  rw [alignmentEnforced_of_regime H.ready.el0 H.ready.noAArch32Above hFs.v1 hFs.regime] at hAs
  refine ⟨(hfeat _).trans hM.lse2, (hfeat _).trans hM.noMTE2, ?_⟩
  rw [alignmentEnforced_of_regime hstep.user.el0 hstep.user.noAArch32Above hFX.v1 hFX.regime]
  simp only [Register.SCTLR_EL1, Register.SCTLR_EL2, Regs.ref_BitVec_64, e1, e2]
  exact hAs



theorem sve_fetch_frame {s : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} {sF sX : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (H : SveFetchHyp s c acc) (reach : ReachExec s sF sX drawn w) (mem : Mem.Store.MemPremises s) :
    CycleExecReady sX ∧ DataMemoryBacked sX ∧ Mem.Store.MemPremises sX ∧ ExecInvW [] sX sX := by
  obtain ⟨frame,backed,_⟩ := sve_reachExec_execInv H reach
  obtain ⟨phase,exec,cfg,it,_⟩ := frame.1
  exact ⟨phase,backed,sve_memPremises_reachExec H reach mem,execInvW_start [] sX phase exec cfg it⟩

end
end IsaWitness.Chip.GB10
