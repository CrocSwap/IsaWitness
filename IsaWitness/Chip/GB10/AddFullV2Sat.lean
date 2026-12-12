/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3ClassifiedFullV2
public import IsaWitness.Chip.GB10.LandScopeSat
public import IsaWitness.Std.Cycle.Proof.S3LandScopeKinds
import all IsaWitness.Std.Cycle.Proof.S3LandScopeKinds
import all IsaWitness.Std.Cycle.Proof.S3PartTakenFinalScoped
public import IsaWitness.Std.Cycle.Proof.S3EsbLink
import all IsaWitness.Chip.GB10.W11CfgScopeSatT
import all IsaWitness.Std.Cycle.Stmt.S3ScopedV1
import all IsaWitness.Std.Cycle.OutcomeDefs

public import IsaWitness.Std.Cycle.Proof.S3CycleEvents
public import IsaWitness.Std.Cycle.Proof.S3Prefix
public import IsaWitness.Chip.GB10.CycleL2Sat
import all IsaWitness.Chip.GB10.CycleL2Sat
public import IsaWitness.Chip.GB10.W11TdccMapped
import all IsaWitness.Chip.GB10.W11TdccMapped
import all IsaWitness.Chip.GB10.W11TdccRegs
public import IsaWitness.Std.Cycle.Proof.S3PartTakenFinalScopedImp
import all IsaWitness.Std.Cycle.Proof.S3PartTakenFinalScopedImp
import all IsaWitness.Std.Cycle.Proof.S3W11CfgAtoms
public import IsaWitness.Std.Cycle.Proof.PilotC2
public import IsaWitness.Std.Cycle.Proof.S3SeeRetryV2Sat
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Chip IsaWitness.Chip.GB10 IsaWitness.Chip.GB10.CycleL2Sat

namespace IsaWitness.Chip.GB10.W11TdccL2Sat
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000
private noncomputable def pendCheck (s : State) : Bool :=
  match UserView.cycleDraws s with
  | .ok req s0 =>
    match TakePendingInterrupts req s0 with
    | .ok false _ => true
    | _ => false
  | _ => false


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
  have H := mapped_baseT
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

theorem add_reach :
    S3Hyp fullInventory (Mapped.st false) (Mapped.wCfg false) (Mapped.wAcc false) ∧
    ∃ sF sX drawn, ReachExec (Mapped.st false) sF sX drawn 0x91000000#32 := by
  obtain ⟨s4,sF,sX,drawn,hreach,hF,hmid,_⟩ := mapped_run
  exact ⟨⟨mapped_baseT,Mapped.dataBacked⟩,sF,sX,drawn,s4,hreach,hF,hmid⟩
private theorem ca_add_of_calls {cs : List CallKind} (hcs : ∀ k ∈ cs, landKindOK k = true) {p : Prog} (h : p.Calls cs) :
    ∀ {G : Regs → Prop}, p.CallArgs @LandScopeQ357S G := by
  induction h with
  | done => intro _; exact .done
  | setRegs _ ih => intro _; exact .setRegs ih
  | bump _ ih => intro _; exact .bump ih
  | skip _ ih => intro _; exact .skip ih
  | peek _ ih => intro _; exact .peek fun v => ih v
  | choose _ ih => intro _; exact .choose fun v => ih v
  | test _ _ iht ihe => intro _; exact .test iht ihe
  | raise => intro _; exact .raise
  | @call α c k hk _ ih =>
    intro G
    refine .call (fun s _ => ?_) (fun v => ih v)
    have hd := hcs _ (hk s)
    generalize c s = call at hd ⊢
    cases call with
    | sys op => cases op <;> simp [Call.kind, landKindOK] at hd
    | defect d => simp [Call.kind, landKindOK] at hd
    | _ => exact ⟨⟨trivial,trivial⟩,trivial⟩


private theorem add_calls : allForms.all (fun f =>
    (0x91000000#32 &&& f.mask != f.value) || match fullInventory f with
    | none => true
    | some W => W.effects.calls.all landKindOK) = true := by decide +kernel

/-- The mapped ADD has a reachable execution in the full V2 scope. -/
public theorem add_fullV2_sat (real : Type) [SailReal real] [SailReal.Laws real] :
    ∃ s c acc, S3Hyp fullInventory s c acc ∧ CfgScope s ∧
      S3RunScope real (@LandScopeQ357S) fullInventory s ∧
      (∃ sF sX dr, ReachExec s sF sX dr 0x91000000#32) ∧
      S3ConclusionV2 real fullInventory s c acc := by
  obtain ⟨hh,sF,sX,dr,he⟩ := add_reach
  have hc : CfgScope (Mapped.st false) := by unfold CfgScope; decide +kernel
  have hs : S3RunScope real (@LandScopeQ357S) fullInventory (Mapped.st false) := by
    intro a b u x w d cs hr hE
    obtain rfl := LandScopeSat.reachExec_word_unique hr he
    have hm := execForm_mask hE
    have hk := List.all_eq_true.mp add_calls d.form (IsaWitness.Std.Cycle.Proof.allForms_mem d.form)
    rw [hm, d.inInv] at hk
    simp only [bne_self_eq_false, Bool.false_or] at hk
    exact ca_add_of_calls (fun k h => List.all_eq_true.mp hk k h)
      (d.witness.effects.calls_ok cs hE.1 real d.fields)
  exact ⟨_,_,_,hh,hc,hs,⟨_,_,_,he⟩,s3ClassifiedFullV2 real _ _ _ hh hc hs⟩

end IsaWitness.Chip.GB10.W11TdccL2Sat
