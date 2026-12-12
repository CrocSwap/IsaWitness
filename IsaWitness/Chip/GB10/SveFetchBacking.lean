/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.SveFetchExec
public import IsaWitness.Std.Cycle.Proof.S3ReachExecInv
import all IsaWitness.Std.Cycle.Proof.S3ReachExecInv
import all IsaWitness.Std.Cycle.Outcome
import all IsaWitness.Std.Cycle.DataMemory
import all IsaWitness.Std.Cycle.Proof.S3Parts
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.Cycle.Proof.S3Fetch
import all IsaWitness.Std.Cycle.Proof.S4Fetch
import all IsaWitness.Std.Cycle.Kit.Taken.Internal.TakenInv
import all IsaWitness.Std.Cycle.Proof.S3PartsSat
import all IsaWitness.Std.UserView.Cycle.Internal.CycleExecuteFrames
import all IsaWitness.Std.UserView.Cycle.Internal.CycleEncoding
import all IsaWitness.Std.UserView.UserView.ReleaseSetupFrame
import all IsaWitness.Std.UserView.Cycle.Internal.CycleStmt
import all IsaWitness.Std.Kit.LoadStore.BigEndian
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.UserView.Fetch.Internal.ArchFactsProof.C2a
import all IsaWitness.Std.Arch.Memory.Internal.StorePair
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.UserView.CycleExecuteFrames
open IsaWitness.Std.Kit.Core.ObservationFrame
open IsaWitness.Std.Cycle.Proof
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxHeartbeats 2200000
public section

theorem sve_reachExec_execInv {s : IsaWitness.Std.State} {c : Translate.Cfg}
    {acc : AccessDescriptor} (H : SveFetchHyp s c acc)
    {sF sX : IsaWitness.Std.State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (hReach : ReachExec s sF sX drawn w) :
    ExecInv sX sX ∧ DataMemoryBacked sX ∧ sX.regs.PSTATE.nRW = 0#1 ∧ sX.regs.FeatureImpl = s.regs.FeatureImpl := by
  obtain ⟨hExecX, ha64X, hFIX_base⟩ := sve_reachExec_execInv_base H hReach
  obtain ⟨s4, hRF, hFetch, hMid⟩ := hReach
  obtain ⟨hU4, _, hPC4, _, hFI4, hMem4, hCfg4, hFW4, hScopeT, hSCR4, hIT4⟩ :=
    sve_s4_chain s c acc H H.hnoReset s4 drawn hRF
  obtain ⟨w', hEqW, hRegsF, hStepF, alt, haltMem, pa, a, g, p, haltOk, _⟩ :=
    sve_fetchInstr_ok_facts s c acc H H.hnoReset H.noResidual H.hnoIllegal H.syncCfg H.nonSecure
      s4 drawn hRF (.__A64, w) sF hFetch
  have hwEq : w = w' := (Prod.mk.inj hEqW).2
  subst hwEq
  have hMemX_F : sX.mem = sF.mem := userMid_mem_eq sF .__A64 w hStepF hMid
  have hCfgX : ∀ va, Translate.cfgAt sX va = Translate.cfgAt s va := by
    intro va
    have h1 : Translate.cfgAt sX va = Translate.cfgAt sF va :=
      ArchFacts.cfgAtControlLocal sF sX va (agree_transCtl_userMid sF sX w hStepF hMid)
    have h2 : Translate.cfgAt sF va = Translate.cfgAt s4 va :=
      ArchFacts.cfgAtControlLocal s4 sF va (by rw [hRegsF]; exact agree_transCtl_fetchRegs s4)
    exact h1.trans (h2.trans (hCfg4 va))
  have hIn : Translate.InScope s s.regs._PC acc c := by cases H.tr <;> assumption
  have hMemF_upd : ∃ uo : Option Translate.LeafUpdate,
      sF.mem = Translate.applyUpdate c.ee s.mem uo ∧
      (∀ u, uo = some u → ∃ alt' ∈ (Translate.translate c (Translate.memOf s)
        (Translate.accessOf acc true) s.regs._PC).alts, alt'.update = some u) := by
    by_cases hal : s.regs._PC.toNat % 4 = 0
    · have scope0 : FetchScope s :=
        ⟨⟨H.ready.el0, H.ready.aarch64, H.hnoIllegal, hal, H.noStep⟩, H.ready.cfg.debugOff.mdscr.1, ⟨acc, c, H.hacc, hIn⟩⟩
      have scope4 := hScopeT scope0
      obtain ⟨a', _, _, ha', _, hfa, _, _⟩ := ifetchAcc_run H.hacc
      subst ha'
      have hlen := Translate.singleAlt c (Translate.memOf s) (Translate.accessOf a' true) s.regs._PC H.noResidual
      have haltEq : (Translate.translate c (Translate.memOf s) (Translate.accessOf a' true) s.regs._PC).alts = [alt] := by
        cases hx : (Translate.translate c (Translate.memOf s) (Translate.accessOf a' true) s.regs._PC).alts with
        | nil => rw [hx] at haltMem; cases haltMem
        | cons x l =>
          cases l with
          | nil =>
            rw [hx] at haltMem
            simp only [List.mem_singleton] at haltMem
            subst haltMem; rfl
          | cons y l => rw [hx] at hlen; simp at hlen
      have hokRes : Translate.okResult (Translate.translate c (Translate.memOf s) fetchAccess s.regs._PC) =
          some (pa, alt.update) := by
        rw [← hfa]; unfold Translate.okResult; rw [haltEq]
        rcases alt with ⟨o, u⟩
        simp only at haltOk
        subst haltOk; rfl
      cases H.tr with
      | mapped _ _ allOk =>
        obtain ⟨pa2, a2, g2, p2, hok2, hmmio, _, hbacked⟩ := allOk alt haltMem
        rw [haltOk] at hok2
        injection hok2 with hpa _ _ _
        subst hpa
        have hw : fetchWord? s s.regs._PC = some (altWord s c alt pa) :=
          fetchWord_readWordLE s _ c pa alt.update hIn.cfg hal hokRes hmmio hbacked
        have hw4 : fetchWord? s4 s4.regs._PC = some (altWord s c alt pa) := by rw [hFW4, hPC4]; exact hw
        obtain ⟨tF, c4, pa4, u4, hrun4, hcfg4', hok4', _, hmem4', _⟩ := s4_fetchInstr_mapped s4 scope4 _ hw4
        rw [hPC4] at hrun4
        have hEqF : tF = sF := (EStateM.Result.ok.inj (hrun4.symm.trans hFetch)).2
        subst hEqF
        have hc4 : c4 = c := by
          have h1 : Translate.cfgAt s4 s4.regs._PC = some c := by rw [hCfg4, hPC4]; exact hIn.cfg
          rw [h1] at hcfg4'; exact Option.some.inj hcfg4'.symm
        subst c4
        have hokEq : Translate.okResult (Translate.translate c (Translate.memOf s4) fetchAccess s4.regs._PC) =
            some (pa, alt.update) := by
          have hm4 : Translate.memOf s4 = Translate.memOf s := by unfold Translate.memOf; rw [hMem4]
          rw [hm4, hPC4]; exact hokRes
        rw [hokEq] at hok4'
        have huEq : u4 = alt.update := (Prod.mk.inj (Option.some.inj hok4')).2.symm
        subst huEq
        rw [hMem4] at hmem4'
        exact ⟨alt.update, hmem4', fun u hu => ⟨alt, haltMem, hu⟩⟩
      | fault _ _ _ _ allFault =>
        have hf := allFault alt haltMem
        rw [haltOk] at hf; cases hf
    · have hsec4 : UserView.NonSecureCycle s4.regs := by
        have hfeat : ∀ f, featureAt s4.regs f = featureAt s.regs f := fun f => by simp [featureAt, hFI4]
        unfold UserView.NonSecureCycle
        exact ⟨by rw [hfeat]; exact H.nonSecure.1, by simpa only [Regime.haveEL, hfeat] using H.nonSecure.2.1,
          by rw [hSCR4]; exact H.nonSecure.2.2⟩
      have hsync4 : CycleSynchronousEntryConfig s4.regs := by
        have hfeat : ∀ f, featureAt s4.regs f = featureAt s.regs f := fun f => by simp [featureAt, hFI4]
        have hl := H.syncCfg.1
        exact ⟨⟨by rw [hfeat]; exact hl.1, by rw [hfeat]; exact hl.2.1,
          ⟨by rw [hfeat]; exact hl.2.2.1.1, by rw [hfeat]; exact hl.2.2.1.2.1, by rw [hfeat]; exact hl.2.2.1.2.2⟩,
          by rw [hfeat]; exact hl.2.2.2.1, by rw [hfeat]; exact hl.2.2.2.2.1,
          by rw [hfeat]; exact hl.2.2.2.2.2.1, by rw [hfeat]; exact hl.2.2.2.2.2.2.1,
          by rw [hfeat]; exact hl.2.2.2.2.2.2.2.1,
          hU4.implementationParameters⟩,
          by rw [hfeat]; exact H.syncCfg.2.1, by rw [hfeat]; exact H.syncCfg.2.2⟩
      obtain ⟨_, hErr, _⟩ := fetchAlign_entry s4 hU4 (by rw [hPC4]; exact hal) hsync4 hsec4 hIT4
      rw [hPC4, hFetch] at hErr; cases hErr
  obtain ⟨uo, hMemF_eq, hUo⟩ := hMemF_upd
  have hMemX_eq : sX.mem = Translate.applyUpdate c.ee s.mem uo := hMemX_F.trans hMemF_eq
  let sM : IsaWitness.Std.State := { s with mem := sX.mem }
  have hTI : TakenInv s sM := by
    cases uo with
    | none =>
      have hm : sM.mem = s.mem := hMemX_eq
      exact takenInv_congr hm rfl (takenInv_refl s)
    | some u =>
      obtain ⟨alt', halt', hu'⟩ := hUo u rfl
      exact takenInv_update (takenInv_refl s) hIn.cfg rfl halt' hu' rfl hMemX_eq
  have hMemOfEq : Translate.memOf sX = Translate.memOf sM := rfl
  have hBackedRam : ∀ a, BackedRam s a → BackedRam sX a := fun a ha =>
    ⟨by rw [hMemX_eq]; exact Mem.Store.applyUpdate_isSome c.ee s.mem uo a ha.1, ha.2⟩
  have hLittleX : ∀ k : AccessType, Translate.runVal (BigEndian k) sX = some false := by
    intro k
    have hStepX := (execW_iff.1 (execInv_iff.1 hExecX).1).1.1
    have hSyncX := (execW_iff.1 (execInv_iff.1 hExecX).1).2.1.1
    have hRunS := bigEndian_run_noNV2 k s H.ready.el0 H.ready.aarch64 H.ready.aa64el0 H.ready.noAArch32Above H.syncCfg.2.2
    have hRunX := bigEndian_run_noNV2 k sX hStepX.user.el0 hStepX.user.aarch64 hStepX.user.aa64el0 hStepX.user.noAArch32Above hSyncX.2.2
    have hValS : Translate.runVal (BigEndian k) s = some (LdstKit.BigEnd.bigEnd0 s.regs) := by
      unfold Translate.runVal; rw [hRunS]
    have hValX : Translate.runVal (BigEndian k) sX = some (LdstKit.BigEnd.bigEnd0 sX.regs) := by
      unfold Translate.runVal; rw [hRunX]
    have hEndS : LdstKit.BigEnd.bigEnd0 s.regs = false :=
      Option.some.inj (hValS.symm.trans (H.hdataBacked.littleEndian k))
    have hB64X : ∀ bk : Bank_BitVec_64,
        bk ∈ ([.HCR_EL2, .SCR_EL3, .SCTLR_EL1, .SCTLR_EL2] : List Bank_BitVec_64) →
        sX.regs.bank_BitVec_64 bk = s.regs.bank_BitVec_64 bk := by
      intro bk hbk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hbk
      have hMidEq : sX.regs.bank_BitVec_64 bk = sF.regs.bank_BitVec_64 bk := by
        rcases hbk with rfl | rfl | rfl | rfl <;>
          exact userMid_stable (setupStable_b64 _ (by decide) (by decide) (by decide) (by decide) (by decide)) sF .__A64 w hStepF hMid
      have hFetchEq : sF.regs.bank_BitVec_64 bk = s4.regs.bank_BitVec_64 bk := by
        rw [hRegsF]; rfl
      exact hMidEq.trans (hFetchEq.trans (sve_s4_b64_eq H hRF bk))
    have hFIX : sX.regs.FeatureImpl = s.regs.FeatureImpl := by
      have h1 := userMid_stable setupStable_featureImpl sF .__A64 w hStepF hMid
      rw [hRegsF] at h1
      exact h1.trans hFI4
    have hEndEq : LdstKit.BigEnd.bigEnd0 sX.regs = LdstKit.BigEnd.bigEnd0 s.regs := by
      unfold LdstKit.BigEnd.bigEnd0 LdstKit.sctlr0 SimdAccess.hostAt SimdAccess.el2At SimdAccess.hostBits SimdAccess.hasEL2 SimdAccess.hasEL3 SimdAccess.nonSecure SimdAccess.secureEL2 SimdAccess.secureEL2Allowed
      have h1 := hB64X .HCR_EL2 (by simp)
      have h2 := hB64X .SCR_EL3 (by simp)
      have h3 := hB64X .SCTLR_EL1 (by simp)
      have h4 := hB64X .SCTLR_EL2 (by simp)
      simp only [Register.HCR_EL2, Register.SCR_EL3, Register.SCTLR_EL1, Register.SCTLR_EL2,
        Regs.ref_BitVec_64, featureAt, hFIX, h1, h2, h3, h4]; rfl
    rw [hValX, hEndEq, hEndS]
  refine ⟨hExecX, ?_, ha64X, hFIX_base⟩
  exact
    { cfg := fun va => by rw [hCfgX]; exact H.hdataBacked.cfg va
      walkBacked := fun va c' hc' a' ha' d hd i hi => by
        rw [hCfgX] at hc'
        rw [hMemOfEq] at hd
        have ⟨hReads, _⟩ := takenInv_translate hTI hc' a'
        rw [hReads] at hd
        exact hBackedRam _ (H.hdataBacked.walkBacked va c' hc' a' ha' d hd i hi)
      pageBacked := fun va c' hc' a' ha' alt' halt' pa' attrs' nG' gp' hok' => by
        rw [hCfgX] at hc'
        rw [hMemOfEq] at halt'
        have ⟨_, hAlts⟩ := takenInv_translate hTI hc' a'
        obtain ⟨alt0, halt0, hok0⟩ := hAlts alt' halt' pa' attrs' nG' gp' hok'
        obtain ⟨hBound, hPage⟩ := H.hdataBacked.pageBacked va c' hc' a' ha' alt0 halt0 pa' attrs' nG' gp' hok0
        exact ⟨hBound, fun i hi => hBackedRam _ (hPage i hi)⟩
      tablesProtected := fun va c' hc' a' ha' hw' alt' halt' pa' attrs' nG' gp' hok' va2 c2 hc2 a2 d hd => by
        rw [hCfgX] at hc' hc2
        rw [hMemOfEq] at halt' hd
        have ⟨_, hAlts⟩ := takenInv_translate hTI hc' a'
        obtain ⟨alt0, halt0, hok0⟩ := hAlts alt' halt' pa' attrs' nG' gp' hok'
        have ⟨hReads2, _⟩ := takenInv_translate hTI hc2 a2
        rw [hReads2] at hd
        exact H.hdataBacked.tablesProtected va c' hc' a' ha' hw' alt0 halt0 pa' attrs' nG' gp' hok0 va2 c2 hc2 a2 d hd
      littleEndian := hLittleX }

end
end IsaWitness.Chip.GB10
