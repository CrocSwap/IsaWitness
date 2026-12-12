/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
import all IsaWitness.Std.Cycle.Stmt.S3ScopedV1
public import IsaWitness.Chip.GB10.AutiaCycleScope
public import IsaWitness.Std.Cycle.Proof.S3ClassifiedFullV2
import all IsaWitness.Std.Cycle.Proof.S3ScopedV2
import all IsaWitness.Std.Cycle.Stmt.S3ScopedV1
import all IsaWitness.Std.Cycle.OutcomeDefs

public import IsaWitness.Std.Cycle.Proof.S3CycleEvents
public import IsaWitness.Std.Cycle.Proof.S3Prefix
public import IsaWitness.Chip.GB10.CycleL2Sat
import all IsaWitness.Chip.GB10.CycleL2Sat
public import IsaWitness.Chip.GB10.AutiaV2Mapped
import all IsaWitness.Chip.GB10.AutiaV2Mapped
import all IsaWitness.Chip.GB10.W11TdccRegs
public import IsaWitness.Std.Cycle.Proof.S3PartTakenFinalScopedImp
import all IsaWitness.Std.Cycle.Proof.S3PartTakenFinalScopedImp
import all IsaWitness.Std.Cycle.Proof.S3W11CfgAtoms
public import IsaWitness.Std.Cycle.Proof.PilotC2
public import IsaWitness.Std.Cycle.Proof.S3SeeRetryV2Sat
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Chip IsaWitness.Chip.GB10 IsaWitness.Chip.GB10.CycleL2Sat

namespace IsaWitness.Chip.GB10.W11TdccL2Sat.AutiaProbe
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
private noncomputable def pendCheck (s : State) : Bool :=
  match UserView.cycleDraws s with
  | .ok req s0 =>
    match TakePendingInterrupts req s0 with
    | .ok false _ => true
    | _ => false
  | _ => false


private theorem mapped_class (f : Form) (h : classifyForm (Mapped.wordAt false) = some f) :
    (fullInventory f).isSome = true := by
  have hc := SeeRetryV2Sat.armC_autia_sat.1
  change classifyForm 0xD50321BF#32 = some f at h
  rw [hc] at h
  cases h
  rfl
private theorem mapped_ne : classifyForm (Mapped.wordAt false) ≠ none := by
  change classifyForm 0xD50321BF#32 ≠ none
  rw [SeeRetryV2Sat.armC_autia_sat.1]; simp
private theorem mapped_base :
    S3HypBase fullInventory (Mapped.st false) (Mapped.wCfg false) (Mapped.wAcc false) := by
  obtain ⟨m, k, _, emu, el0, a64, see⟩ := Mapped.st_cfg (u := false)
  obtain ⟨btt, il, ss, ls64, ns⟩ := vhe_regs_new
  obtain ⟨sync, intc⟩ := gb10_entryConfigs (Mapped.st false) m (CycleL2Cfg.gb10_userReadyCycle _ m k emu el0 a64 see)
  have hldx : Cycle.Proof.LdxpOverlap128Word (Mapped.wordAt false) = false := by decide +kernel
  exact
    { ready := CycleL2Cfg.gb10_userReadyCycle _ m k emu el0 a64 see, hacc := Mapped.acc_eq, tr := Mapped.htr,
      witnessed := by
        intro alt halt pa a g p hok f hf; rw [Mapped.wordOf halt hok] at hf; exact mapped_class f hf
      classified := by
        intro alt halt pa a g p hok; rw [Mapped.wordOf halt hok]; exact mapped_ne
      noResidual := mapped_residuals (u := false)
      noLdxpDefect := by intro alt halt pa a g p hok; rw [Mapped.wordOf halt hok]; exact hldx
      noStep := ss, hnoReset := btt, hnoIllegal := il, syncCfg := sync, intCfg := intc
      ls64Out := fun h => by
        change featureAt vheWitnessT.regs .FEAT_LS64 = true at h; rw [ls64] at h; cases h
      nonSecure := ns, memCfg := Mapped.memPremises
      gcsEnRes0 := fun _ => by
        change _get_SCR_EL3_Type_GCSEn (Register.SCR_EL3.get vheWitnessT.regs) = 0#1
        exact (gb10ScrGcsEnRes0_iff _).1 (gb10ScrGcsEnRes0_T)
      invCanon := fun _ _ h => h
      ls64Dep := fun h => by
        have hv : featureAt vheWitnessT.regs .FEAT_LS64_V = false := vLs64V
        have ha : featureAt vheWitnessT.regs .FEAT_LS64_ACCDATA = false := vLs64Acc
        change featureAt vheWitnessT.regs .FEAT_LS64_V = true ∨
          featureAt vheWitnessT.regs .FEAT_LS64_ACCDATA = true at h
        rw [hv, ha] at h; simp at h
      noImpDefSys := by intro alt halt pa a g p hok; rw [Mapped.wordOf halt hok]; decide +kernel
      esbCfg := by
        intro alt halt pa a g p hok hesb; rw [Mapped.wordOf halt hok] at hesb; exact absurd hesb (by decide +kernel)
      noMteStoreOnly := vMteSO
      pmuUserOff := vPmu
      mte4PAuth2 := fun h => by
        change featureAt vheWitnessT.regs .FEAT_MTE4 = true at h; rw [vMte4] at h; cases h
      el3SysTrapRes0 :=
        ⟨fun _ => by
          change _get_CPTR_EL3_Type_ESM (Register.CPTR_EL3.get vheWitnessT.regs) = 0#1
          exact (gb10CptrEl3EsmRes0_iff _).1 (gb10CptrEl3EsmRes0_T),
         fun _ _ => by
          change _get_SCR_EL3_Type_PIEn (Register.SCR_EL3.get vheWitnessT.regs) = 0#1
          exact (gb10ScrPienRes0_iff _).1 (gb10ScrPienRes0_T)⟩ }

private theorem mapped_noPending :
    ∃ req s0 s1, UserView.cycleDraws (Mapped.st false) = .ok req s0 ∧ TakePendingInterrupts req s0 = .ok false s1 := by
  have h : pendCheck (Mapped.st false) = true := by decide +kernel
  unfold pendCheck at h
  split at h
  · rename_i req s0 h0
    split at h
    · rename_i s1 h1
      exact ⟨req, s0, s1, h0, h1⟩
    · cases h
  · cases h

private theorem mapped_run :
    ∃ (s4 sF sX : State) (drawn : __InstrEnc × BitVec 32), ReachFetch (Mapped.st false) s4 drawn ∧
      (__FetchInstr (Mapped.st false).regs._PC : SailM (__InstrEnc × BitVec 32)) s4 = .ok (.__A64, Mapped.wordAt false) sF ∧
      userMid .__A64 (Mapped.wordAt false) sF = .ok () sX ∧ FetchScope (Mapped.st false) ∧ fetchWord? (Mapped.st false) (Mapped.st false).regs._PC = some (Mapped.wordAt false) := by
  have H := mapped_base
  obtain ⟨req, s0, s1, hd, hp⟩ := mapped_noPending
  obtain ⟨s2, drawn, s3, s4, hrc, hpre, hfa⟩ :=
    partPrefix_of_btt fullInventory (Mapped.st false) (Mapped.wCfg false) (Mapped.wAcc false) H H.hnoReset req s0 s1 hd hp
  have hreach : ReachFetch (Mapped.st false) s4 drawn := ⟨req, s0, s1, s2, s3, hd, hp, hrc, hpre, hfa⟩
  obtain ⟨-, hStep4, hPC, -, -, -, -, hFW, hScopeT, -, -⟩ :=
    s4_chain fullInventory (Mapped.st false) (Mapped.wCfg false) (Mapped.wAcc false) H H.hnoReset s4 drawn hreach
  have hal : (Mapped.st false).regs._PC.toNat % 4 = 0 := by rw [Mapped.pc0]; rfl
  have hIn : InScope (Mapped.st false) (Mapped.st false).regs._PC (Mapped.wAcc false) (Mapped.wCfg false) := by
    cases H.tr <;> assumption
  have scope0 : FetchScope (Mapped.st false) :=
    ⟨⟨H.ready.el0, H.ready.aarch64, H.hnoIllegal, hal, H.noStep⟩, H.ready.cfg.debugOff.mdscr.1,
      ⟨Mapped.wAcc false, Mapped.wCfg false, H.hacc, hIn⟩⟩
  -- the word view answers at the cycle start (the mapped branch of `fetch_cases`)
  obtain ⟨a', st', -, ha', -, hfa', -, -⟩ := ifetchAcc_run H.hacc
  rw [ha'] at hfa'
  have hlen := Translate.singleAlt (Mapped.wCfg false) (memOf (Mapped.st false)) (accessOf (Mapped.wAcc false) true)
    (Mapped.st false).regs._PC H.noResidual
  obtain ⟨alt, halt⟩ : ∃ alt, (translate (Mapped.wCfg false) (memOf (Mapped.st false)) (accessOf (Mapped.wAcc false) true)
      (Mapped.st false).regs._PC).alts = [alt] := by
    cases hx : (translate (Mapped.wCfg false) (memOf (Mapped.st false)) (accessOf (Mapped.wAcc false) true)
        (Mapped.st false).regs._PC).alts with
    | nil => rw [hx] at hlen; cases hlen
    | cons x l =>
      cases l with
      | nil => exact ⟨x, rfl⟩
      | cons y l => rw [hx] at hlen; simp at hlen
  have hmem' : alt ∈ (translate (Mapped.wCfg false) (memOf (Mapped.st false)) (accessOf (Mapped.wAcc false) true)
      (Mapped.st false).regs._PC).alts := by rw [halt]; simp
  have hw : fetchWord? (Mapped.st false) (Mapped.st false).regs._PC = some (Mapped.wordAt false) := by
    cases H.tr with
    | mapped _ _ allOk =>
      obtain ⟨pa, a, g, p, hok, hmmio, -, hbacked⟩ := allOk alt hmem'
      have hokRes : okResult (translate (Mapped.wCfg false) (memOf (Mapped.st false)) fetchAccess
          (Mapped.st false).regs._PC) = some (pa, alt.update) := by
        rw [← hfa']; unfold okResult; rw [halt]
        rcases alt with ⟨o, u⟩
        simp only at hok
        subst hok
        rfl
      have h0 := fetchWord_readWordLE _ _ _ pa alt.update hIn.cfg hal hokRes hmmio hbacked
      rw [Mapped.wordOf hmem' hok] at h0
      exact h0
    | fault k l _ _ hall =>
      have hf := hall alt hmem'
      obtain ⟨-, a, g, p, ho⟩ := Mapped.good (u := false) (by rw [Mapped.pc0] at hmem'; exact hmem')
      rw [hf] at ho; cases ho
  have hw4 : fetchWord? s4 s4.regs._PC = some (Mapped.wordAt false) := by rw [hFW, hPC]; exact hw
  obtain ⟨sF, hF, hStepF⟩ := fetchOk_of_word s4 hStep4 (hScopeT scope0) _ hw4
  rw [hPC] at hF
  obtain ⟨sX, hmid⟩ := userMid_ok sF .__A64 _ hStepF
  exact ⟨s4, sF, sX, drawn, hreach, hF, hmid, scope0, hw⟩

theorem autia_reach :
    S3Hyp fullInventory (Mapped.st false) (Mapped.wCfg false) (Mapped.wAcc false) ∧
    ∃ sF sX drawn, ReachExec (Mapped.st false) sF sX drawn 0xD50321BF#32 := by
  obtain ⟨s4,sF,sX,drawn,hreach,hF,hmid,_⟩ := mapped_run
  exact ⟨⟨mapped_base,Mapped.dataBacked⟩,sF,sX,drawn,s4,hreach,hF,hmid⟩
theorem autia_el (real : Type) [SailReal real] [SailReal.Laws real] :
    ∃ t, (__TopLevel (real := real) () : SailM Unit) (Mapped.st false) = .ok () t ∧ t.regs.PSTATE.EL = 0#2 := by
  obtain ⟨_,_,_,_,_,_,_,scope,hw⟩ := mapped_run
  obtain ⟨_,_,_,_,t,hr,_,_,_,_,_,_,_,_,hel⟩ :=
    pilotC2_autiaHint_seeRetry real (Mapped.st false) mapped_base.ready mapped_base.hnoReset
      scope mapped_base.nonSecure (by decide +kernel) hw mapped_noPending
  exact ⟨t,hr,hel⟩

/-- A mapped hint really reaches the new retry arm. The original outcome is impossible. -/
public theorem autia_fullV2_sat (real : Type) [SailReal real] [SailReal.Laws real] :
    ∃ s c acc, S3Hyp fullInventory s c acc ∧ CfgScope s ∧
      S3RunScope real (@LandScopeQ357S) fullInventory s ∧
      (∃ sF sX dr, ReachExec s sF sX dr 0xD50321BF#32) ∧
      S3ConclusionV2 real fullInventory s c acc ∧
      ∃ t, (__TopLevel (real := real) () : SailM Unit) s = .ok () t ∧
        NoTargetRetryV2 real fullInventory s t ∧ ¬ CycleOutcome real fullInventory s t := by
  obtain ⟨hh,sF,sX,dr,he⟩ := autia_reach
  have hc : CfgScope (Mapped.st false) := by unfold CfgScope; decide +kernel
  have hs := AutiaV2.scope real (@LandScopeQ357S) he
  have h := s3ClassifiedFullV2 real _ _ _ hh hc hs
  refine ⟨_,_,_,hh,hc,hs,⟨_,_,_,he⟩,h,?_⟩
  obtain ⟨t,ht,hel⟩ := autia_el real
  obtain ⟨_,t',ht',ho,_⟩ := h
  rw [ht] at ht'
  cases ht'
  have hn := AutiaV2.impossible real he hel
  exact ⟨t,ht,Or.resolve_left ho hn,hn⟩

end IsaWitness.Chip.GB10.W11TdccL2Sat.AutiaProbe
