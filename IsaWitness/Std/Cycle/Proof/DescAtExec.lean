/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.FlatDescTaken
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Flat.FlatDefs
public import IsaWitness.Std.Cycle.Proof.S3ReachExecInv
import all IsaWitness.Std.Cycle.Proof.S3ReachExecInv
import all IsaWitness.Std.Cycle.Proof.S3Fetch
import all IsaWitness.Std.Cycle.Proof.S4Fetch
import all IsaWitness.Std.Cycle.Proof.S3Parts
import all IsaWitness.Std.Cycle.Outcome
import all IsaWitness.Std.Cycle.Kit.Taken.Internal.TakenInv
open IsaWitness.Std.Leak
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.UserView.CycleExecuteFrames
open IsaWitness.Std.Kit.Core.ObservationFrame

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public theorem reachFetch_memTaken {inv : InventoryWitnesses} {s : IsaWitness.Std.State} {c : Translate.Cfg}
    {acc : AccessDescriptor} (H : S3HypBase inv s c acc)
    {s4 : IsaWitness.Std.State} {drawn : __InstrEnc × BitVec 32}
    (hReach : ReachFetch s s4 drawn) :
    TakenInv s {s4 with tags := s.tags} ∧ ∀ q, Translate.cfgAt s4 q = Translate.cfgAt s q := by
  obtain ⟨_, _, _, _, _, hm, hc, _⟩ := s4_chain inv s c acc H H.hnoReset s4 drawn hReach
  exact ⟨takenInv_congr hm rfl (takenInv_refl s), hc⟩

/-- Retain the initial tags because only the fetched memory and translation controls
are used to transport descriptor separation and physical address uniqueness. -/
public theorem reachExec_memTaken {inv : InventoryWitnesses} {s : IsaWitness.Std.State} {c : Translate.Cfg}
    {acc : AccessDescriptor} (H : S3HypBase inv s c acc)
    {sF sX : IsaWitness.Std.State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (hReach : ReachExec s sF sX drawn w) :
    TakenInv s {sX with tags := s.tags} ∧ ∀ q, Translate.cfgAt sX q = Translate.cfgAt s q := by
  obtain ⟨s4, hRF, hFetch, hMid⟩ := hReach
  obtain ⟨hU4, _, hPC4, _, hFI4, hMem4, hCfg4, hFW4, hScopeT, hSCR4, hIT4⟩ :=
    s4_chain inv s c acc H H.hnoReset s4 drawn hRF
  obtain ⟨w', hEqW, hRegsF, hStepF, alt, haltMem, pa, a, g, p, haltOk, _⟩ :=
    fetchInstr_ok_facts inv s c acc H H.hnoReset H.noResidual H.hnoIllegal H.syncCfg H.nonSecure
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
  exact ⟨takenInv_congr rfl rfl hTI, hCfgX⟩

public theorem reachFetch_descDisjoint {inv : InventoryWitnesses} {s : IsaWitness.Std.State} {c : Translate.Cfg}
    {acc : AccessDescriptor} (H : S3HypBase inv s c acc)
    {s4 : IsaWitness.Std.State} {drawn : __InstrEnc × BitVec 32}
    (hReach : ReachFetch s s4 drawn) (hd : DescDisjoint s) :
    DescDisjoint s4 := by
  obtain ⟨ti, cfg⟩ := reachFetch_memTaken H hReach
  exact hd.of_taken ti cfg

public theorem reachExec_descDisjoint {inv : InventoryWitnesses} {s : IsaWitness.Std.State} {c : Translate.Cfg}
    {acc : AccessDescriptor} (H : S3HypBase inv s c acc)
    {sF sX : IsaWitness.Std.State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (hReach : ReachExec s sF sX drawn w) (hd : DescDisjoint s) :
    DescDisjoint sX := by
  obtain ⟨ti, cfg⟩ := reachExec_memTaken H hReach
  exact hd.of_taken ti cfg

end IsaWitness.Std.Cycle.Proof
