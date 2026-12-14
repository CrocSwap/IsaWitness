/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleFrameBase
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.Config
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Run
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleProfilingRead
public import IsaWitness.ModelIface.Step.Agreement.Internal.RegimeAgreement
public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.WKeep.InstTactic

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Step.StepFacts]
  [hCfg : IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
  [hRun : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Run.Facts]

noncomputable section
@[expose] public section

/-! [P] (D903): Clean register-only agreement for `StatisticalProfilingEnabled` and
`BranchRecordAllowed` (excluding `SPESampleAddress*`/`SPESamplePreviousBranchAddressValid`,
and independent of `mem`/`tags`/`events`). -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.LocAlg
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL
open IsaWitness.Std.Exception.Drive (Same)
open IsaWitness.Std.Kit.Core.ObservationFrame

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

namespace IsaWitness.ModelIface.Step.S3StepReadyRegs

/-- Register read set for `StatisticalProfilingEnabled` and `BranchRecordAllowed`,
with the unused SPE sample registers dropped so it is disjoint from `userMidFp`. -/
def cleanBranchReads : List Loc :=
  regimeReads ++
    [.bBitVec_64 .BRBFCR_EL1, .bBitVec_64 .MDCR_EL3, .bBitVec_64 .BRBCR_EL1,
     .bBitVec_64 .BRBCR_EL2, .bBitVec_64 .TCR_EL1, .bBitVec_64 .TCR_EL2, .bBitVec_64 .TCR_EL3,
     .bBitVec_64 .MDCR_EL2, .bBitVec_64 .PMBLIMITR_EL1, .bBitVec_64 .PMBSR_EL1,
     .bBitVec_64 .PMSCR_EL1, .bBitVec_64 .PMSCR_EL2,
     .bBitVec_64 .PMSIDR_EL1, .bBool .SPESampleInFlight] ++
    Mem.CallFootprintCore.allPStateLocs

def SameChoices (s t : State) : Prop :=
  s.choiceState = t.choiceState ∧ s.choiceOcc = t.choiceOcc

@[irreducible] def CleanQuery {α : Type} (p : SailM α) : Prop :=
  ∀ s t, Agree cleanBranchReads s.regs t.regs → SameChoices s t →
    match p s, p t with
    | .ok a s', .ok b t' => a = b ∧ Agree cleanBranchReads s'.regs t'.regs ∧ SameChoices s' t'
    | .error e1 s', .error e2 t' =>
      e1 = e2 ∧ Agree cleanBranchReads s'.regs t'.regs ∧ SameChoices s' t'
    | _, _ => False

theorem cleanQuery_run {α : Type} {p : SailM α} (h : CleanQuery p) {s t : State}
    (hr : Agree cleanBranchReads s.regs t.regs) (hc : SameChoices s t) :
    match p s, p t with
    | .ok a s', .ok b t' => a = b ∧ Agree cleanBranchReads s'.regs t'.regs ∧ SameChoices s' t'
    | .error e1 s', .error e2 t' =>
      e1 = e2 ∧ Agree cleanBranchReads s'.regs t'.regs ∧ SameChoices s' t'
    | _, _ => False := by
  unfold CleanQuery at h; exact h s t hr hc

theorem cleanQuery_closed : ClosedRL (Agree cleanBranchReads) @CleanQuery where
  pure := fun _ => by
    unfold CleanQuery; intro s t hr hc; exact ⟨rfl, hr, hc⟩
  bind := fun x f hx hf => by
    unfold CleanQuery at hx hf ⊢
    intro s t hr hc
    have h1 := hx s t hr hc
    cases hx1 : x s <;> cases hx2 : x t <;> simp only [hx1, hx2, bind, EStateM.bind] at h1 ⊢
    · obtain ⟨rfl, hr', hc'⟩ := h1; exact hf _ _ _ hr' hc'
    · exact h1
  throw := fun _ => by
    unfold CleanQuery; intro s t hr hc; exact ⟨rfl, hr, hc⟩
  readReg := fun r hEq => by
    unfold CleanQuery; intro s t hr hc
    exact ⟨hEq s.regs t.regs hr, hr, hc⟩
  logEvent := fun _ => by
    unfold CleanQuery; intro s t hr hc; exact ⟨rfl, hr, hc⟩
  occLabel := fun n => by
    unfold CleanQuery; intro s t hr hc
    simp only [occLabel, PreSail.occLabel, EStateM.bind,
      MonadStateOf.modifyGet, modifyGet, EStateM.modifyGet, SameChoices] at hc ⊢
    exact ⟨by rw [hc.2], hr, hc.1, by rw [hc.2]⟩
  chooseAt := fun q l => by
    unfold CleanQuery; intro s t hr hc
    simp only [PreSail.chooseAt, bind, EStateM.bind, Pure.pure, EStateM.pure, get, getThe,
      MonadStateOf.get, EStateM.get]
    exact ⟨by rw [hc.1], hr, hc⟩
  choose := fun q => by
    unfold CleanQuery; intro s t hr hc
    unfold PreSail.choose
    simp only [modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, SameChoices] at hc ⊢
    exact ⟨by rw [hc.1], hr, by rw [hc.1], hc.2⟩
  writeByte := fun _ _ => by
    unfold CleanQuery; intro s t hr hc; exact ⟨rfl, hr, hc⟩
  tryCatch := fun x f hx hf => by
    unfold CleanQuery at hx hf ⊢
    intro s t hr hc
    have h1 := hx s t hr hc
    cases hx1 : x s <;> cases hx2 : x t <;>
      simp only [hx1, hx2, EStateM.tryCatch, EStateM.Backtrackable.restore,
        EStateM.Backtrackable.save] at h1 ⊢
    · exact h1
    · obtain ⟨rfl, hr', hc'⟩ := h1; exact hf _ _ _ hr' hc'

private theorem clean_pstateEL_bind {α : Type} (f : BitVec 2 → SailM α)
    (finish : ∀ el, CleanQuery (f el)) :
    CleanQuery (do let p ← readReg Register.PSTATE; f p.EL) := by
  unfold CleanQuery
  intro s t hr hc
  have hel : s.regs.PSTATE.EL = t.regs.PSTATE.EL :=
    SimdAccess.agree_pstateField hr .EL (by decide)
  change match (f s.regs.PSTATE.EL) s, (f t.regs.PSTATE.EL) t with
    | .ok a s', .ok b t' => a = b ∧ Agree cleanBranchReads s'.regs t'.regs ∧ SameChoices s' t'
    | .error e1 s', .error e2 t' =>
      e1 = e2 ∧ Agree cleanBranchReads s'.regs t'.regs ∧ SameChoices s' t'
    | _, _ => False
  rw [hel]
  exact cleanQuery_run (finish _) hr hc

private theorem clean_pstateNRW_bind {α : Type} (f : BitVec 1 → SailM α)
    (finish : ∀ nrw, CleanQuery (f nrw)) :
    CleanQuery (do let p ← readReg Register.PSTATE; f p.nRW) := by
  unfold CleanQuery
  intro s t hr hc
  have hnrw : s.regs.PSTATE.nRW = t.regs.PSTATE.nRW :=
    SimdAccess.agree_pstateField hr .nRW (by decide)
  change match (f s.regs.PSTATE.nRW) s, (f t.regs.PSTATE.nRW) t with
    | .ok a s', .ok b t' => a = b ∧ Agree cleanBranchReads s'.regs t'.regs ∧ SameChoices s' t'
    | .error e1 s', .error e2 t' =>
      e1 = e2 ∧ Agree cleanBranchReads s'.regs t'.regs ∧ SameChoices s' t'
    | _, _ => False
  rw [hnrw]
  exact cleanQuery_run (finish _) hr hc

private theorem agree_b64_c {a b : Regs} (h : Agree cleanBranchReads a b)
    (k : Bank_BitVec_64) (hk : Loc.bBitVec_64 k ∈ cleanBranchReads) :
    a.bank_BitVec_64 k = b.bank_BitVec_64 k := by
  have := congrArg (fun r : Regs => r.bank_BitVec_64 k) (h _ hk)
  simpa [Loc.copy, RegMap.set] using this

private theorem agree_b32_c {a b : Regs} (h : Agree cleanBranchReads a b)
    (k : Bank_BitVec_32) (hk : Loc.bBitVec_32 k ∈ cleanBranchReads) :
    a.bank_BitVec_32 k = b.bank_BitVec_32 k := by
  have := congrArg (fun r : Regs => r.bank_BitVec_32 k) (h _ hk)
  simpa [Loc.copy, RegMap.set] using this

private theorem agree_bBool_c {a b : Regs} (h : Agree cleanBranchReads a b)
    (k : Bank_Bool) (hk : Loc.bBool k ∈ cleanBranchReads) :
    a.bank_Bool k = b.bank_Bool k := by
  have := congrArg (fun r : Regs => r.bank_Bool k) (h _ hk)
  simpa [Loc.copy, RegMap.set] using this

private theorem agree_feat_c {a b : Regs} (h : Agree cleanBranchReads a b) :
    a.FeatureImpl = b.FeatureImpl := by
  have := congrArg (fun r : Regs => r.FeatureImpl) (h (.field .FeatureImpl) (by decide))
  simpa [Loc.copy] using this

private theorem agree_pstate_c {a b : Regs} (h : Agree cleanBranchReads a b) :
    a.PSTATE = b.PSTATE :=
  allPstate_agree h (fun l hl => List.mem_append_right _ hl)

macro "clean_read" : tactic => `(tactic| (
  intro a b ha
  first
  | exact agree_feat_c ha
  | exact agree_pstate_c ha
  | exact agree_b64_c ha .HCR_EL2 (by decide)
  | exact agree_b64_c ha .SCR_EL3 (by decide)
  | exact agree_b32_c ha .SCR (by decide)
  | exact agree_b64_c ha .BRBFCR_EL1 (by decide)
  | exact agree_b64_c ha .MDCR_EL3 (by decide)
  | exact agree_b64_c ha .BRBCR_EL1 (by decide)
  | exact agree_b64_c ha .BRBCR_EL2 (by decide)
  | exact agree_b64_c ha .TCR_EL1 (by decide)
  | exact agree_b64_c ha .TCR_EL2 (by decide)
  | exact agree_b64_c ha .TCR_EL3 (by decide)
  | exact agree_b64_c ha .MDCR_EL2 (by decide)
  | exact agree_b64_c ha .PMBLIMITR_EL1 (by decide)
  | exact agree_b64_c ha .PMBSR_EL1 (by decide)
  | exact agree_b64_c ha .PMSCR_EL1 (by decide)
  | exact agree_b64_c ha .PMSCR_EL2 (by decide)
  | exact agree_b64_c ha .PMSIDR_EL1 (by decide)
  | exact agree_bBool_c ha .SPESampleInFlight (by decide)
  | exact agree_bBool_c ha .v8Ap0_IMPLEMENTED (by decide)
  | exact agree_bBool_c ha .FEAT_RME_IMPLEMENTED (by decide)
  | exact agree_bBool_c ha .FEAT_VHE_IMPLEMENTED (by decide)
  | exact agree_bBool_c ha .FEAT_SEL2_IMPLEMENTED (by decide)
  | exact agree_bBool_c ha .FEAT_AA64EL0_IMPLEMENTED (by decide)
  | exact agree_bBool_c ha .FEAT_AA64EL1_IMPLEMENTED (by decide)
  | exact agree_bBool_c ha .FEAT_AA64EL2_IMPLEMENTED (by decide)
  | exact agree_bBool_c ha .FEAT_AA64EL3_IMPLEMENTED (by decide)
  | exact agree_bBool_c ha .FEAT_AA32EL0_IMPLEMENTED (by decide)
  | exact agree_bBool_c ha .FEAT_AA32EL1_IMPLEMENTED (by decide)
  | exact agree_bBool_c ha .FEAT_AA32EL2_IMPLEMENTED (by decide)
  | exact agree_bBool_c ha .FEAT_AA32EL3_IMPLEMENTED (by decide)))

macro "clean_step" : tactic => `(tactic| repeat' (first
  | rl_heads cleanQuery_closed resolving clean_read
  | ev_known_inst IsaWitness.ModelIface.Step.S3StepReadyRegs.CleanAuto
  | rl_prims cleanQuery_closed resolving clean_read
  | ev_unfold_head
  | (subst_vars; dsimp -zeta only [Eq.ndrec_symm])))

theorem CleanAuto.ArmFull.Functions.IsFeatureImplemented (f : Feature) :
    CleanQuery (IsFeatureImplemented f) := by
  unfold _root_.ArmFull.Functions.IsFeatureImplemented
  clean_step

theorem CleanAuto.ArmFull.Functions.HaveEL (el : BitVec 2) : CleanQuery (HaveEL el) := by
  unfold _root_.ArmFull.Functions.HaveEL; clean_step

theorem CleanAuto.ArmFull.Functions.HaveVirtHostExt (u : Unit) :
    CleanQuery (HaveVirtHostExt u) := by
  cases u; unfold _root_.ArmFull.Functions.HaveVirtHostExt; clean_step

theorem CleanAuto.ArmFull.Functions.HaveRME (u : Unit) : CleanQuery (HaveRME u) := by
  cases u; unfold _root_.ArmFull.Functions.HaveRME; clean_step

theorem CleanAuto.ArmFull.Functions.HaveSecureEL2Ext (u : Unit) :
    CleanQuery (HaveSecureEL2Ext u) := by
  cases u; unfold _root_.ArmFull.Functions.HaveSecureEL2Ext; clean_step

theorem CleanAuto.ArmFull.Functions.SecureOnlyImplementation (u : Unit) :
    CleanQuery (SecureOnlyImplementation u) := by
  cases u; unfold _root_.ArmFull.Functions.SecureOnlyImplementation; clean_step

theorem CleanAuto.ArmFull.Functions.HaveSecureState (u : Unit) :
    CleanQuery (HaveSecureState u) := by
  cases u; unfold _root_.ArmFull.Functions.HaveSecureState; clean_step

theorem CleanAuto.ArmFull.Functions.EffectiveSCR_EL3_NS (u : Unit) :
    CleanQuery (EffectiveSCR_EL3_NS u) := by
  cases u; unfold _root_.ArmFull.Functions.EffectiveSCR_EL3_NS; clean_step

theorem CleanAuto.ArmFull.Functions.Unreachable (u : Unit) : CleanQuery (Unreachable u) := by
  cases u; unfold _root_.ArmFull.Functions.Unreachable; clean_step

theorem CleanAuto.ArmFull.Functions.HaveAArch32 (u : Unit) : CleanQuery (HaveAArch32 u) := by
  cases u; unfold _root_.ArmFull.Functions.HaveAArch32; clean_step

theorem CleanAuto.ArmFull.Functions.HaveAArch64 (u : Unit) : CleanQuery (HaveAArch64 u) := by
  cases u; unfold _root_.ArmFull.Functions.HaveAArch64; clean_step

theorem CleanAuto.ArmFull.Functions.ELUsingAArch32 (el : BitVec 2) :
    CleanQuery (ELUsingAArch32 el) := by
  unfold _root_.ArmFull.Functions.ELUsingAArch32; clean_step

theorem CleanAuto.ArmFull.Functions.IsSecureEL2Enabled (u : Unit) :
    CleanQuery (IsSecureEL2Enabled u) := by
  cases u; unfold _root_.ArmFull.Functions.IsSecureEL2Enabled; clean_step

theorem CleanAuto.ArmFull.Functions.EL2Enabled (u : Unit) : CleanQuery (EL2Enabled u) := by
  cases u; unfold _root_.ArmFull.Functions.EL2Enabled; clean_step

theorem CleanAuto.ArmFull.Functions.ELIsInHost (el : BitVec 2) : CleanQuery (ELIsInHost el) := by
  unfold _root_.ArmFull.Functions.ELIsInHost; clean_step

theorem CleanAuto.ArmFull.Functions.IsInHost (u : Unit) : CleanQuery (IsInHost u) := by
  cases u; unfold _root_.ArmFull.Functions.IsInHost
  exact clean_pstateEL_bind _ (fun el => CleanAuto.ArmFull.Functions.ELIsInHost el)

theorem CleanAuto.ArmFull.Functions.SecurityStateAtEL (el : BitVec 2) :
    CleanQuery (SecurityStateAtEL el) := by
  unfold _root_.ArmFull.Functions.SecurityStateAtEL; clean_step

theorem CleanAuto.ArmFull.Functions.CurrentSecurityState (u : Unit) :
    CleanQuery (CurrentSecurityState u) := by
  cases u; unfold _root_.ArmFull.Functions.CurrentSecurityState
  exact clean_pstateEL_bind _ (fun el => CleanAuto.ArmFull.Functions.SecurityStateAtEL el)

theorem CleanAuto.ArmFull.Functions.UsingAArch32 (u : Unit) : CleanQuery (UsingAArch32 u) := by
  cases u; unfold _root_.ArmFull.Functions.UsingAArch32
  let after (nrw : BitVec 1) : SailM Bool := do
    let aarch32 := nrw == 1#1
    let allowed32 ← _root_.ArmFull.Functions.HaveAArch32 ()
    if !allowed32 then
      ArmFull.assert (!aarch32) "sail-inputs/03-v8_base.sail:4029.32-4029.33"
    let allowed64 ← _root_.ArmFull.Functions.HaveAArch64 ()
    if !allowed64 then
      ArmFull.assert aarch32 "sail-inputs/03-v8_base.sail:4032.22-4032.23"
    pure aarch32
  change CleanQuery (do let p ← readReg Register.PSTATE; after p.nRW)
  apply clean_pstateNRW_bind after
  intro nrw; dsimp only [after]; clean_step

theorem CleanAuto.ArmFull.Functions.HaveBRBEv1p1 (u : Unit) : CleanQuery (HaveBRBEv1p1 u) := by
  cases u; unfold _root_.ArmFull.Functions.HaveBRBEv1p1; clean_step

theorem branchRecordAllowed_clean (el : BitVec 2) : CleanQuery (BranchRecordAllowed el) := by
  unfold BranchRecordAllowed; clean_step

theorem CleanAuto.ArmFull.Functions.HaveStatisticalProfiling (u : Unit) :
    CleanQuery (HaveStatisticalProfiling u) := by
  cases u; unfold _root_.ArmFull.Functions.HaveStatisticalProfiling; clean_step

theorem CleanAuto.ArmFull.Functions.C27bSelect (allowed : BitVec 256) :
    CleanQuery (C27bSelect allowed) := by
  unfold _root_.ArmFull.Functions.C27bSelect; clean_step

private theorem reservedSimpleAllowed_clean (i : Int) :
    CleanQuery (C27bSimpleAllowed .Unpredictable_RESERVEDNSxB i) := by
  change CleanQuery (if i != 4 then if i != 5 then
    (do pure ((← HaveSecureEL2Ext ()) || (i ≥b 2))) else pure false else pure false)
  clean_step

private theorem reservedConstrain_clean (width : Nat) :
    CleanQuery (ConstrainUnpredictableBits .Unpredictable_RESERVEDNSxB width) := by
  unfold ConstrainUnpredictableBits
  repeat'
    first
    | (ev_head C27bSimpleAllowed; exact reservedSimpleAllowed_clean _)
    | rl_heads cleanQuery_closed resolving clean_read
    | ev_known_inst IsaWitness.ModelIface.Step.S3StepReadyRegs.CleanAuto
    | rl_prims cleanQuery_closed resolving clean_read
    | ev_unfold_head
    | (subst_vars; dsimp -zeta only [Eq.ndrec_symm])

theorem CleanAuto.ArmFull.Functions.ProfilingBufferOwner (u : Unit) :
    CleanQuery (ProfilingBufferOwner u) := by
  cases u; unfold _root_.ArmFull.Functions.ProfilingBufferOwner
  repeat'
    first
    | (ev_head ConstrainUnpredictableBits; exact reservedConstrain_clean _)
    | rl_heads cleanQuery_closed resolving clean_read
    | ev_known_inst IsaWitness.ModelIface.Step.S3StepReadyRegs.CleanAuto
    | rl_prims cleanQuery_closed resolving clean_read
    | ev_unfold_head
    | (subst_vars; dsimp -zeta only [Eq.ndrec_symm])

theorem CleanAuto.ArmFull.Functions.ProfilingBufferEnabled (u : Unit) :
    CleanQuery (ProfilingBufferEnabled u) := by
  cases u; unfold _root_.ArmFull.Functions.ProfilingBufferEnabled; clean_step

theorem CleanAuto.ArmFull.Functions.StatisticalProfilingEnabled__1 (el : BitVec 2) :
    CleanQuery (StatisticalProfilingEnabled__1 el) := by
  unfold _root_.ArmFull.Functions.StatisticalProfilingEnabled__1; clean_step

theorem statisticalProfiling_clean (u : Unit) :
    CleanQuery (StatisticalProfilingEnabled u) := by
  cases u; unfold StatisticalProfilingEnabled
  exact clean_pstateEL_bind _
    (fun el => CleanAuto.ArmFull.Functions.StatisticalProfilingEnabled__1 el)

source_projection_frame br_keep_rr : fun (el : BitVec 2) => BranchRecordAllowed el
  using IsaWitness.Std.Exception.rmte

theorem answers_of_clean_agree {α : Type} {p : SailM α} {s t : State} {v : α}
    (hq : CleanQuery p) (hf : Preserves IsaWitness.Std.Exception.rmte p)
    (hag : Agree cleanBranchReads s.regs t.regs) (h : Debug.Answers p s v) :
    Debug.Answers p t v := by
  intro u same
  let initial : State := { u with regs := s.regs, mem := s.mem, tags := s.tags, events := s.events }
  have agrees : Same s initial := ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨w, first, _⟩ := h initial agrees
  have hag' : Agree cleanBranchReads initial.regs u.regs := by
    change Agree cleanBranchReads s.regs u.regs
    rw [same.1]; exact hag
  have outcome := cleanQuery_run hq hag' ⟨rfl, rfl⟩
  rw [first] at outcome
  cases actual : p u with
  | error e failed => rw [actual] at outcome; exact outcome.elim
  | ok a finish =>
    rw [actual] at outcome
    have ha : v = a := outcome.1
    subst ha
    have sameFinish := success_projection IsaWitness.Std.Exception.rmte p hf u finish v actual
    have preserved : Same u finish := by
      simpa only [Same, IsaWitness.Std.Exception.rmte, Prod.mk.injEq] using sameFinish
    exact ⟨finish, actual, preserved⟩

theorem stepReady_same_regs_ec {s t : State} (regs : t.regs = s.regs)
    (h : UserView.StepReady s) : UserView.StepReady t := by
  have hag : Agree cleanBranchReads s.regs t.regs := by
    rw [regs]; exact fun k _ => LocAlg.copy_self k _
  obtain ⟨word, readWord, hde, tda, status⟩ := h.off.noHalt.edscr
  obtain ⟨u, before, _⟩ := readWord s ⟨rfl, rfl, rfl, rfl⟩
  rw [hRun.edscr_read_run] at before
  have decoded := (EStateM.Result.ok.inj before).1
  have readWordT : Debug.Answers (EDSCR_read ()) t word := by
    rw [← decoded, ← regs]; exact hCfg.edscr_answers _
  refine ⟨⟨?_, ⟨⟨word, readWordT, hde, tda, status⟩, ?_, ?_⟩, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simpa only [regs] using h.off.mdscr
  · have origin : Same s s := ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨u1, r1, _⟩ := hCfg.edeccr_answers s s origin
    obtain ⟨u2, r2, _⟩ := h.off.noHalt.edeccr s origin
    rw [r1] at r2
    have h0 : BitVec.slice (Register.OSECCR_EL1.get s.regs) 0 32 = 0#32 :=
      (EStateM.Result.ok.inj r2).1
    rw [← h0, ← regs]; exact hCfg.edeccr_answers t
  · simpa only [regs] using h.off.noHalt.edecr
  · exact answers_of_clean_agree (statisticalProfiling_clean ()) (CycleReads.sp_keep ())
      hag h.off.speOff
  · simpa only [regs] using h.off.speIdle
  · rw [regs]
    exact answers_of_clean_agree (branchRecordAllowed_clean s.regs.PSTATE.EL) (br_keep_rr _)
      hag h.off.brbeOff
  · simpa only [regs] using h.user.el0
  · simpa only [regs] using h.user.aarch64
  · simpa only [regs] using h.user.noAArch32Above
  · simpa only [regs] using h.user.securityEncoding
  · simpa only [regs] using h.user.aa64el0
  · simpa only [regs] using h.user.pmuCounters
  · simpa only [regs] using h.cycle
  · simpa only [regs] using h.btt

end IsaWitness.ModelIface.Step.S3StepReadyRegs
end
