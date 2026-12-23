/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Cycle.Interface.S4
public import IsaWitness.Cycle.Proof.S3V2.Defs
public import IsaWitness.Arch.Interface.Facts
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Security
import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Facts
import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.PropsWalk
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchWord
public import IsaWitness.ModelIface.Step.Interface.S3ExecSet
public import IsaWitness.ModelIface.Step.Interface.S3ExecChain
public import IsaWitness.ModelIface.Step.Interface.S3MemHelpers
import IsaWitness.Base.Tools.HostRegime

public section
noncomputable section

/-! [P] (D903): Shared `s4_chain_v2` / `fetchInstr_ok_facts_v2` and discharge of
`S3V2Top.Facts.s3_partMid`. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace IsaWitness.Std.Cycle.Proof.S3V2
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.UserView.LocAlg

variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
  [hSec : IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
  [hTF : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
  [hPW : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
  [hFW : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
  [hES : IsaWitness.ModelIface.Step.S3ExecSet.Facts]
  [hEC : IsaWitness.ModelIface.Step.S3ExecChain.Facts]
  [hMH : IsaWitness.ModelIface.Step.S3MemHelpers.Facts]

private theorem cycleExecReady_of_s3Hyp {canon inv : InventoryWitnesses} {s : State}
    {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG canon inv s c acc) : CycleExecReady s :=
  ⟨⟨H.ready.cfg.debugOff,
    ⟨H.ready.el0, H.ready.aarch64, H.ready.noAArch32Above,
     H.ready.securityEncoding, H.ready.aa64el0, H.ready.census.pmuCounters⟩,
    H.ready.cfg.cycleReady, H.hnoReset⟩,
   H.nonSecure⟩

private def prefixFp : Footprint :=
  [.bBitVec_32 ._EDSCR, .field .ShouldAdvanceIT, .field .ShouldAdvanceSS]

@[expose] def prefixRegFn (r : Regs) : Regs :=
  { Register._EDSCR.set
      (_update_EDSCR_Type_PipeAdv (IsaWitness.Std.Exception.edscrB r) 1#1) r with
    ShouldAdvanceIT := false, ShouldAdvanceSS := true }

private theorem prefixFp_frames : Footprint.Frames prefixFp prefixRegFn := fun r => by
  simp only [prefixFp, prefixRegFn, Footprint.restore, List.foldl_cons, List.foldl_nil, Loc.copy,
    Register._EDSCR, Regs.ref_BitVec_32]
  have h : (r.bank_BitVec_32.set ._EDSCR
      (_update_EDSCR_Type_PipeAdv (IsaWitness.Std.Exception.edscrB r) 1#1)).set
      ._EDSCR (r.bank_BitVec_32 ._EDSCR) = r.bank_BitVec_32 := by
    funext k; simp only [RegMap.set]; by_cases hk : k = ._EDSCR <;> simp [hk]
  cases r; simp_all

private theorem prefixFp_transCtl_disj :
    ∀ k ∈ ArchFacts.translationControlLocs, ∀ l ∈ prefixFp, LocAlg.overlap k l = false := by
  intro k hk
  unfold ArchFacts.translationControlLocs at hk
  rw [List.mem_append] at hk
  rcases hk with hk | hk
  · have hb : ([ .bBitVec_64 .HCR_EL2, .bBitVec_64 .SCR_EL3,
      .bBitVec_64 .TCR_EL1, .bBitVec_64 .TCR_EL2, .bBitVec_64 .TCR2_EL1, .bBitVec_64 .TCR2_EL2,
      .bBitVec_128 ._TTBR0_EL1, .bBitVec_128 ._TTBR1_EL1, .bBitVec_128 ._TTBR0_EL2,
      .bBitVec_128 .TTBR1_EL2, .bBitVec_64 .SCTLR_EL1, .bBitVec_64 .SCTLR_EL2,
      .bBitVec_64 .SCTLR2_EL1, .bBitVec_64 .SCTLR2_EL2, .bBitVec_64 .MAIR_EL1,
      .bBitVec_64 .MAIR_EL2, .bBitVec_64 .PIR_EL1, .bBitVec_64 .PIRE0_EL1,
      .bBitVec_64 .PIR_EL2, .bBitVec_64 .PIRE0_EL2, .bBitVec_64 .ID_AA64MMFR0_EL1,
      .bBitVec_64 .ID_AA64MMFR1_EL1, .bBitVec_64 .ID_AA64MMFR2_EL1,
      .bBitVec_64 .ID_AA64MMFR3_EL1, .field .FeatureImpl, .field .VariantImplemented,
      .bBool .__tlb_enabled, .bBitVec_64 .TTBR0_NS, .bBitVec_64 .TTBR1_NS,
      .bBitVec_64 .TTBR0_S, .bBitVec_64 .TTBR1_S, .bInt .__supported_pa_size,
      .bBitVec_2 .__impdef_TG0, .bBitVec_2 .__impdef_TG1, .bInt .__block_bbm_implemented,
      .bBitVec_64 .HCRX_EL2, .bBitVec_64 .MAIR2_EL1, .bBitVec_64 .MAIR2_EL2,
      .bBitVec_64 .TCR_EL3, .bBitVec_64 .SCTLR_EL3, .bBitVec_64 .MAIR_EL3,
      .bBitVec_64 .TTBR0_EL3, .bBitVec_32 .NSACR, .bBitVec_32 ._HCR, .bBitVec_32 .SCR,
      .pstate .EL, .pstate .nRW, .bBitVec_64 .HTTBR ] : List Loc).all
      (fun x => prefixFp.all (fun l => !LocAlg.overlap x l)) = true := by decide
    intro l hl; simpa using List.all_eq_true.mp (List.all_eq_true.mp hb k hk) l hl
  · have hbool : ∀ ls : List Loc, ls.all (fun x => match x with | .bBool _ => true | _ => false) =
        true → ∀ x ∈ ls, ∀ l ∈ prefixFp, LocAlg.overlap x l = false := by
      intro ls hall x hx l hl
      have := List.all_eq_true.mp hall x hx
      cases x with
      | bBool b =>
        simp only [prefixFp, List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl <;> rfl
      | _ => cases this
    have hsplit : ∀ (ls : List Loc) (n : Nat),
        (∀ x ∈ ls.take n, ∀ l ∈ prefixFp, LocAlg.overlap x l = false) →
        (∀ x ∈ ls.drop n, ∀ l ∈ prefixFp, LocAlg.overlap x l = false) →
        ∀ x ∈ ls, ∀ l ∈ prefixFp, LocAlg.overlap x l = false := fun ls n hA hB x hx => by
      rw [← List.take_append_drop n ls, List.mem_append] at hx
      exact hx.elim (hA x) (hB x)
    exact hsplit ArchFacts.implementedLocs 100 (hbool _ (by decide))
      (hsplit _ 100 (hbool _ (by decide)) (hbool _ (by decide))) k hk

private theorem s1Enabled_ifetch_eq_gpr {r : Regime} (hv1 : Translate.isV1Regime r = true)
    (u : State) :
    Translate.runVal (AArch64_S1Enabled r .AccessType_IFETCH) u =
      Translate.runVal (AArch64_S1Enabled r .AccessType_GPR) u := by
  cases r <;> simp only [Translate.isV1Regime] at hv1
  all_goals try cases hv1
  all_goals rfl

private theorem edscr_status_pipe (r : Regs) :
    (Register._EDSCR.get (prefixRegFn r)).extractLsb' 0 6 =
      (Register._EDSCR.get r).extractLsb' 0 6 := by
  change (_update_EDSCR_Type_PipeAdv (IsaWitness.Std.Exception.edscrB r) 1#1).extractLsb' 0 6 =
    (r.bank_BitVec_32 ._EDSCR).extractLsb' 0 6
  ext i hi
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ =>
    unfold _update_EDSCR_Type_PipeAdv IsaWitness.Std.Exception.edscrB
      Sail.BitVec.updateSubrange Sail.BitVec.updateSubrange'
    simp (config := {decide := true}) [BitVec.getElem_or, BitVec.getElem_and,
      BitVec.getElem_shiftLeft]

private theorem userReadyCycle_of_prefix {s s4 : State} (hU : UserReadyCycle s)
    (hC4 : CycleExecReady s4) (hregs4 : s4.regs = prefixRegFn s.regs) :
    UserReadyCycle s4 := by
  have hKmc4 : KernelMaintainedCfg s4.regs := by
    obtain ⟨atoms, edscr, mair, e0pd1⟩ := hU.cfg.software
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a ha
      have h0 := atoms a ha
      rw [hregs4]
      simp only [kernelMaintainedCfgAtoms, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl
      · have hhde : (_update_EDSCR_Type_PipeAdv (IsaWitness.Std.Exception.edscrB s.regs)
            1#1).extractLsb' 14 1 = (s.regs.bank_BitVec_32 ._EDSCR).extractLsb' 14 1 := by
          ext i hi; match i, hi with
          | 0, _ =>
            unfold _update_EDSCR_Type_PipeAdv IsaWitness.Std.Exception.edscrB
              Sail.BitVec.updateSubrange Sail.BitVec.updateSubrange'
            simp (config := {decide := true}) [BitVec.getElem_or, BitVec.getElem_and,
              BitVec.getElem_shiftLeft]
        simpa only [Atom.holds, prefixRegFn, Register._EDSCR, Regs.ref_BitVec_32, RegMap.set,
          ↓reduceIte, hhde] using h0
      · have htda : (_update_EDSCR_Type_PipeAdv (IsaWitness.Std.Exception.edscrB s.regs)
            1#1).extractLsb' 21 1 = (s.regs.bank_BitVec_32 ._EDSCR).extractLsb' 21 1 := by
          ext i hi; match i, hi with
          | 0, _ =>
            unfold _update_EDSCR_Type_PipeAdv IsaWitness.Std.Exception.edscrB
              Sail.BitVec.updateSubrange Sail.BitVec.updateSubrange'
            simp (config := {decide := true}) [BitVec.getElem_or, BitVec.getElem_and,
              BitVec.getElem_shiftLeft]
        simpa only [Atom.holds, prefixRegFn, Register._EDSCR, Regs.ref_BitVec_32, RegMap.set,
          ↓reduceIte, htda] using h0
      · exact h0
      · exact h0
      · exact h0
      · exact h0
      · exact h0
      · exact h0
      · exact h0
      · exact h0
      · exact h0
      · exact h0
      · exact h0
      · exact h0
      · exact h0
      · exact h0
      · exact h0
    · rw [hregs4]
      have hst : ((prefixRegFn s.regs).bank_BitVec_32 ._EDSCR).extractLsb' 0 6 =
          (s.regs.bank_BitVec_32 ._EDSCR).extractLsb' 0 6 := edscr_status_pipe s.regs
      simpa only [Atom.holds, hst] using edscr
    · rw [hregs4]; exact mair.congr rfl rfl rfl rfl rfl rfl
    · rw [hregs4]; exact e0pd1
  have hCensus4 : CensusReady (prefixRegFn s.regs) :=
    ⟨hU.census.debugResources, hU.census.pmuCounters, hU.census.paMax, hU.census.zeroBlock,
     hU.census.brbeRecords, hU.census.rmeDependencies,
     ⟨hU.census.encoding.res0Walk, (hU.census.encoding.mairEncodings.congr rfl rfl rfl rfl rfl rfl),
      hU.census.encoding.gptConfig, hU.census.encoding.realmEL2⟩⟩
  exact {
    el0 := hC4.1.user.el0
    aarch64 := hC4.1.user.aarch64
    aa64el0 := hC4.1.user.aa64el0
    noAArch32Above := hC4.1.user.noAArch32Above
    implementationParameters := by rw [hregs4]; exact hU.implementationParameters
    securityEncoding := hC4.1.user.securityEncoding
    census := by rw [hregs4]; exact hCensus4
    seeClean := by rw [hregs4]; exact hU.seeClean
    noTx := by rw [hregs4]; exact hU.noTx
    cfg := {
      software := hKmc4
      debugOff := hC4.1.off
      catchQuiet := by
        unfold IsaWitness.Std.Exception.CatchQuiet; rw [hregs4]; exact hU.cfg.catchQuiet
      cycleReady := hC4.1.cycle
    }
  }

/-- Shared prefix chain facts at `s4` (from `S3HypFullG` and `ReachFetch`). -/
theorem s4_chain_v2 {canon inv : InventoryWitnesses} {s s4 : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} {drawn : __InstrEnc × BitVec 32}
    (hCL : ArchFacts.CfgAtControlLocal)
    (H : S3HypFullG canon inv s c acc) (hRF : ReachFetch s s4 drawn) :
    CycleExecReady s4 ∧ UserReadyCycle s4 ∧
    s4.mem = s.mem ∧ s4.tags = s.tags ∧ s4.regs = prefixRegFn s.regs ∧
    (∀ va, Translate.cfgAt s4 va = Translate.cfgAt s va) ∧
    (∀ va, fetchWord? s4 va = fetchWord? s va) := by
  have hC0 := cycleExecReady_of_s3Hyp H
  obtain ⟨hC4, hmem4, htags4, hregs4⟩ := hEC.reachFetch_step hC0 hRF
  have hCfg4 : ∀ va, Translate.cfgAt s4 va = Translate.cfgAt s va := fun va => by
    have hag : Agree ArchFacts.translationControlLocs s.regs s4.regs := by
      rw [hregs4]
      exact hES.agree_of_disjoint prefixFp_frames prefixFp_transCtl_disj s.regs
    exact hCL s s4 va hag
  have hFW4 : ∀ va, fetchWord? s4 va = fetchWord? s va := fun va => by
    have hbyte : ∀ a, el0FetchByte? s4 a = el0FetchByte? s a := fun a => by
      unfold el0FetchByte? Translate.memOf
      rw [hCfg4 a, hmem4]
    unfold fetchWord?
    rw [hbyte va, hbyte (va + 1), hbyte (va + 2), hbyte (va + 3)]
  exact ⟨hC4, userReadyCycle_of_prefix H.ready hC4 hregs4, hmem4, htags4, hregs4, hCfg4, hFW4⟩

private theorem bytes_word_v2 (b0 b1 b2 b3 : BitVec 8) :
    ((b3 ++ b2 ++ b1 ++ b0).cast (by decide) : BitVec 32) =
      b0.zeroExtend 32 ||| (b1.zeroExtend 32 <<< 8) |||
      (b2.zeroExtend 32 <<< 16) ||| (b3.zeroExtend 32 <<< 24) := by
  ext i hi
  simp only [BitVec.getElem_cast, BitVec.getElem_append, BitVec.getElem_or,
    BitVec.getElem_shiftLeft, BitVec.getElem_setWidth, BitVec.truncate_eq_setWidth,
    BitVec.zeroExtend_eq_setWidth]
  by_cases h8 : i < 8
  · simp [h8, show i < 16 from by omega, show i < 24 from by omega]
  · have g0 : b0.getLsbD i = false := BitVec.getLsbD_of_ge b0 i (by omega)
    have e16 : i - 8 - 8 = i - 16 := by omega
    have e24 : i - 8 - 8 - 8 = i - 24 := by omega
    by_cases h16 : i < 16
    · simp [h8, h16, g0, show i < 24 from by omega, show i - 8 < 8 from by omega]
    · have g1 : b1.getLsbD (i - 8) = false := BitVec.getLsbD_of_ge b1 (i - 8) (by omega)
      by_cases h24 : i < 24
      · simp [h8, h16, h24, g0, g1, e16, show i - 16 < 8 from by omega,
          show ¬ (i - 8 < 8) from by omega]
      · have g2 : b2.getLsbD (i - 16) = false := BitVec.getLsbD_of_ge b2 (i - 16) (by omega)
        have e24' : i - 16 - 8 = i - 24 := by omega
        simp [h8, h16, h24, g0, g1, g2, e16, e24, e24', show ¬ (i - 16 < 8) from by omega,
          show ¬ (i - 8 < 8) from by omega, BitVec.getLsbD_eq_getElem,
          show i - 24 < 8 from by omega]

/-- Shared successful-fetch facts at `sF` (from `S3HypFullG`, `s4_fetchInstr_stmt`, `ReachFetch`,
and a successful `__FetchInstr`). -/
theorem fetchInstr_ok_facts_v2 {canon inv : InventoryWitnesses} {s s4 sF : State}
    {c : Translate.Cfg} {acc : AccessDescriptor} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (hCL : ArchFacts.CfgAtControlLocal)
    (hSA : ∀ c mem acc va, (Translate.translate c mem acc va).residuals = [] →
      (Translate.translate c mem acc va).alts.length = 1)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (H : S3HypFullG canon inv s c acc) (hRF : ReachFetch s s4 drawn)
    (hF : (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s4 = .ok (.__A64, w) sF) :
    sF.regs = fetchRegs s4 s4.regs._PC ∧ CycleExecReady sF ∧ sF.tags = s.tags ∧
    s4.regs = prefixRegFn s.regs ∧ s4.mem = s.mem ∧ s4.tags = s.tags ∧
    (∀ va, Translate.cfgAt s4 va = Translate.cfgAt s va) ∧
    ∃ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true)
        s.regs._PC).alts,
      ∃ pa a nG gp, alt.outcome = .ok pa a nG gp ∧
        sF.mem = Translate.applyUpdate c.ee s.mem alt.update ∧
        w = readWordLE (Translate.applyUpdate c.ee s.mem alt.update) pa := by
  obtain ⟨hC4, hU4, hmem4, htags4, hregs4, hCfg4, hFW4⟩ := s4_chain_v2 hCL H hRF
  have hPC4 : s4.regs._PC = s.regs._PC := by rw [hregs4]; rfl
  have hIL4 : s4.regs.PSTATE.IL = 0#1 := by rw [hregs4]; exact H.hnoIllegal
  have hSync4 : CycleSynchronousEntryConfig s4.regs := by rw [hregs4]; exact H.syncCfg
  obtain ⟨acc4, hacc4, hty4, hel4, hss4, haccEq4, htx4, hnf4, hff4, hls4, hta4, ha324⟩ :=
    hEC.ifetchAcc_scoped_step hC4
  have hIn0 : Translate.InScope s s.regs._PC acc c := by cases H.tr <;> assumption
  have hAccOrig : Translate.accessOf acc true = fetchAccess := by
    have := hIn0.kind
    -- `H.hacc : ifetchAcc s = some acc` implies `acc.acctype = .AccessType_IFETCH`,
    -- and `accessOf acc true` depends only on `acctype` and `aligned`
    have haccS := hEC.ifetchAcc_scoped_step (cycleExecReady_of_s3Hyp H)
    obtain ⟨a', ha', -, -, -, hfa', -⟩ := haccS
    rw [H.hacc] at ha'
    have := Option.some.inj ha'
    subst this
    exact hfa'
  have hAccEq : Translate.accessOf acc4 true = Translate.accessOf acc true :=
    haccEq4.trans hAccOrig.symm
  have hIn4 : Translate.InScope s4 s4.regs._PC acc4 c := by
    have hc4 : Translate.cfgAt s4 s4.regs._PC = some c := by
      rw [hCfg4, hPC4]; exact hIn0.cfg
    obtain ⟨_, hFacts4⟩ := hTF.cfgAt_facts hc4
    have hSec0 : IsaWitness.Std.Mem.security0 s4.regs = .SS_NonSecure := by
      unfold IsaWitness.Std.Mem.security0
      simp only [hC4.2.1, hC4.2.2.1, hC4.2.2.2, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
      rfl
    have hCurSS : Translate.runVal (CurrentSecurityState ()) s4 = some acc4.ss := by
      rw [hss4]
      have hcur := hSec.securityStateAtEL0_run s4 hC4.1.user.noAArch32Above
        hC4.1.user.securityEncoding
      have hEl0 : s4.regs.PSTATE.EL = EL0 := hC4.1.user.el0
      unfold Translate.runVal CurrentSecurityState
      simp only [bind, EStateM.bind, PreSail.readReg_apply, Register.PSTATE, hEl0, hcur, hSec0]
    have hS1 : Translate.runVal (AArch64_S1Enabled c.regime acc4.acctype) s4 = some true := by
      rw [hty4, s1Enabled_ifetch_eq_gpr hFacts4.v1 s4]; exact hFacts4.s1
    exact {
      cfg := hc4, el0 := hel4, nonsecure := hss4, kind := .inr (.inl hty4)
      plain := ⟨htx4, hnf4, hff4, hls4, hta4, ha324⟩
      s1on := hS1, execEL0 := hC4.1.user.el0, aarch64 := hC4.1.user.aarch64
      aa64el0 := hC4.1.user.aa64el0, noA32 := hC4.1.user.noAArch32Above
      curSS := hCurSS, noSPE := hC4.1.off.speIdle
      debugQuiet := hMH.el0_scope_debug hC4.1.user hC4.1.off hC4.2.1 hSec0
      descMem := by
        have hmemOf : Translate.memOf s4 = Translate.memOf s := by
          unfold Translate.memOf; rw [hmem4]
        intro a ha i hi
        rw [hmemOf, hAccEq, hPC4] at ha
        simpa only [hmem4] using hIn0.descMem a ha i hi
    }
  have hM4 : Mem.Store.MemPremises s4 := by
    have hM0 := H.memCfg
    have hEL0 : s.regs.PSTATE.EL = 0#2 := H.ready.el0
    have hEL4 : s4.regs.PSTATE.EL = 0#2 := hC4.1.user.el0
    have hc0 : Translate.cfgAt s s.regs._PC = some c := hIn0.cfg
    have hc4 : Translate.cfgAt s4 s.regs._PC = some c := (hCfg4 _).trans hc0
    obtain ⟨_, hF0⟩ := hTF.cfgAt_facts hc0
    obtain ⟨_, hF4⟩ := hTF.cfgAt_facts hc4
    have hAlEq : Translate.runVal (AlignmentEnforced ()) s4 =
        Translate.runVal (AlignmentEnforced ()) s := by
      rw [hMH.alignmentEnforced_of_regime hEL4 hC4.1.user.noAArch32Above hF4.v1 hF4.regime,
          hMH.alignmentEnforced_of_regime hEL0 H.ready.noAArch32Above hF0.v1 hF0.regime]
      rw [hregs4]; rfl
    exact {
      lse2 := by rw [hregs4]; exact hM0.lse2
      noMTE2 := by rw [hregs4]; exact hM0.noMTE2
      noAlignCheck := hAlEq.trans hM0.noAlignCheck }
  have hmemOf : Translate.memOf s4 = Translate.memOf s := by unfold Translate.memOf; rw [hmem4]
  have htr4 : FetchTranslationOutcome s4 s4.regs._PC c acc4 := by
    cases H.tr with
    | mapped _ _ allOk =>
      exact .mapped hIn4 hM4 (by
        rw [hmemOf, hAccEq, hPC4, hmem4]; exact allOk)
    | fault k lvl _ _ allFault =>
      exact .fault k lvl hIn4 hM4 (by
        rw [hmemOf, hAccEq, hPC4]; exact allFault)
  have hRes4 : (Translate.translate c (Translate.memOf s4) (Translate.accessOf acc4 true)
      s4.regs._PC).residuals = [] := by
    rw [hmemOf, hAccEq, hPC4]; exact H.noResidual
  obtain ⟨hOut, _⟩ := hS4 s4 c acc4 hU4 hSync4 hacc4 htr4 hIL4 hRes4
  cases hOut with
  | exc cls t hrun _ _ =>
    rw [hPC4] at hrun; rw [hF] at hrun; cases hrun
  | ok w' t hrun haligned halt htags _ =>
    have hrun' : (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s4 =
        .ok (.__A64, w') t := by rw [← hPC4]; exact hrun
    have hEq := EStateM.Result.ok.inj (hrun'.symm.trans hF)
    have hw' : w' = w := (Prod.mk.inj hEq.1).2
    have ht' : t = sF := hEq.2
    subst w' t
    have hal4 : s4.regs._PC.toNat % 4 = 0 := by
      have h0 : s4.regs._PC.toNat % 4 = (s4.regs._PC.extractLsb' 0 2).toNat := by
        simp [BitVec.extractLsb']
      rw [h0, haligned]; rfl
    have scope4 : FetchScope s4 :=
      ⟨⟨hC4.1.user.el0, hC4.1.user.aarch64, hIL4, hal4, by rw [hregs4]; exact H.noStep⟩,
       hC4.1.off.mdscr.1, ⟨acc4, c, hacc4, hIn4⟩⟩
    obtain ⟨alt, haltMem, pa, a, nG, gp, haltOk, hmemF, hwEq, _⟩ := halt
    have hMapped : ∀ alt ∈ (Translate.translate c (Translate.memOf s)
        (Translate.accessOf acc true) s.regs._PC).alts,
        ∃ pa a g p, alt.outcome = .ok pa a g p ∧
          (∀ i < 4, Translate.isMMIO (pa + i) = false) ∧ pa + 4 < 2 ^ 56 ∧
          (∀ i < 4, ((Translate.applyUpdate c.ee s.mem alt.update).get? (pa + i)).isSome) := by
      cases H.tr with
      | mapped _ _ allOk => exact allOk
      | fault k lvl _ _ allFault =>
        rw [hmemOf, hAccEq, hPC4] at haltMem
        have := allFault alt haltMem
        rw [haltOk] at this; cases this
    have haltMemS : alt ∈ (Translate.translate c (Translate.memOf s)
        (Translate.accessOf acc true) s.regs._PC).alts := by
      rw [hmemOf, hAccEq, hPC4] at haltMem; exact haltMem
    obtain ⟨pa', a', g', p', hok', hmmio', _, hbacked'⟩ := hMapped alt haltMemS
    rw [haltOk] at hok'
    have hpaEq : pa' = pa := by cases hok'; rfl
    subst pa'
    have hokRes : Translate.okResult (Translate.translate c (Translate.memOf s4) fetchAccess
        s4.regs._PC) = some (pa, alt.update) := by
      have hlen := hSA c (Translate.memOf s4) fetchAccess s4.regs._PC (by
        rw [← haccEq4]; exact hRes4)
      have hmem' : alt ∈ (Translate.translate c (Translate.memOf s4) fetchAccess
          s4.regs._PC).alts := by rw [← haccEq4]; exact haltMem
      cases hx : (Translate.translate c (Translate.memOf s4) fetchAccess s4.regs._PC).alts with
      | nil => rw [hx] at hlen; cases hlen
      | cons x l =>
        cases l with
        | nil =>
          rw [hx] at hmem'
          have hax : alt = x := List.mem_singleton.mp hmem'
          subst hax
          unfold Translate.okResult; rw [hx]
          rcases alt with ⟨o, u⟩; simp only at haltOk; subst haltOk; rfl
        | cons y l => rw [hx] at hlen; simp at hlen
    have hword4 : fetchWord? s4 s4.regs._PC = some w := by
      have hlane : ∀ i < 4, el0FetchByte? s4 (s4.regs._PC + BitVec.ofNat 64 i) =
          (Translate.applyUpdate c.ee s4.mem alt.update).get? (pa + i) := fun i hi => by
        obtain ⟨hcL, haL⟩ := hFW.fetchWord_translateLane s4 s4.regs._PC c hIn4.cfg hal4 pa
          alt.update hokRes i hi
        simp [el0FetchByte?, hcL, haL, Translate.need, hmmio' i hi]
      have hbk4 : ∀ i < 4,
          ((Translate.applyUpdate c.ee s4.mem alt.update).get? (pa + i)).isSome := by
        rw [hmem4]; exact hbacked'
      obtain ⟨b0, h0⟩ := Option.isSome_iff_exists.1 (hbk4 0 (by decide))
      obtain ⟨b1, h1⟩ := Option.isSome_iff_exists.1 (hbk4 1 (by decide))
      obtain ⟨b2, h2⟩ := Option.isSome_iff_exists.1 (hbk4 2 (by decide))
      obtain ⟨b3, h3⟩ := Option.isSome_iff_exists.1 (hbk4 3 (by decide))
      have e0 : el0FetchByte? s4 s4.regs._PC = some b0 := by
        simpa using (hlane 0 (by decide)).trans h0
      have e1 : el0FetchByte? s4 (s4.regs._PC + 1) = some b1 := (hlane 1 (by decide)).trans h1
      have e2 : el0FetchByte? s4 (s4.regs._PC + 2) = some b2 := (hlane 2 (by decide)).trans h2
      have e3 : el0FetchByte? s4 (s4.regs._PC + 3) = some b3 := (hlane 3 (by decide)).trans h3
      have g0 : (Translate.applyUpdate c.ee s4.mem alt.update).getD pa 0 = b0 := by
        rw [Std.ExtHashMap.getD_eq_getD_getElem?, ← Std.ExtHashMap.get?_eq_getElem?]
        simpa using congrArg (·.getD 0) h0
      have g1 : (Translate.applyUpdate c.ee s4.mem alt.update).getD (pa + 1) 0 = b1 := by
        rw [Std.ExtHashMap.getD_eq_getD_getElem?, ← Std.ExtHashMap.get?_eq_getElem?, h1]; rfl
      have g2 : (Translate.applyUpdate c.ee s4.mem alt.update).getD (pa + 2) 0 = b2 := by
        rw [Std.ExtHashMap.getD_eq_getD_getElem?, ← Std.ExtHashMap.get?_eq_getElem?, h2]; rfl
      have g3 : (Translate.applyUpdate c.ee s4.mem alt.update).getD (pa + 3) 0 = b3 := by
        rw [Std.ExtHashMap.getD_eq_getD_getElem?, ← Std.ExtHashMap.get?_eq_getElem?, h3]; rfl
      unfold fetchWord?
      rw [e0, e1, e2, e3, hwEq]
      show some _ = some _
      congr 1
      simp only [readWordLE, g0, g1, g2, g3]
      exact bytes_word_v2 b0 b1 b2 b3
    obtain ⟨hRegsF, hCF⟩ := hEC.fetch_mapped_regs_step hC4 scope4 hword4 hrun
    exact ⟨hRegsF, hCF, htags.trans htags4, hregs4, hmem4, htags4, hCfg4,
      alt, haltMemS, pa, a, nG, gp, haltOk, hmem4 ▸ hmemF, hmem4 ▸ hwEq⟩

/-- **Discharges `S3V2Top.Facts.s3_partMid`** (D903). -/
theorem s3_partMid (canon : InventoryWitnesses) (hCL : ArchFacts.CfgAtControlLocal)
    (hSA : ∀ c mem acc va, (Translate.translate c mem acc va).residuals = [] →
      (Translate.translate c mem acc va).alts.length = 1)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt) :
    S3V2F.s3_partMid canon := by
  intro inv s c acc H s4 drawn w sF hRF hF
  obtain ⟨_, hCF, _⟩ := fetchInstr_ok_facts_v2 hCL hSA hS4 H hRF hF
  obtain ⟨sX, hmid, _⟩ := hEC.userMid_step sF .__A64 w hCF
  exact ⟨sX, hmid⟩

end IsaWitness.Std.Cycle.Proof.S3V2
