/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3ProfileWeak.Defs
import all IsaWitness.Std.Cycle.Proof.S3ProfileWeak.Defs
public import IsaWitness.Std.Cycle.Proof.S3ExcCallsRunOK
public import IsaWitness.Std.Cycle.Proof.S3TerminalCall
public import IsaWitness.Std.Arch.Debug.Internal.Off.Profile
public import IsaWitness.Std.UserView.Cycle.Internal.CycleExecuteFrames
public import IsaWitness.Std.Kit.Tools.ProjectionFrame
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Proof.S3Exact
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.Cycle.Proof.S3TerminalCall
import all IsaWitness.Std.Cycle.Kit.RunOutcome.Internal.ProgRun
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ExecInvSat
import all IsaWitness.Std.UserView.Cycle.Internal.CycleExecuteFrames

/-!
# S3 Gap 15 (`Call.profile`): Weak-mode profiling calls and `LateProf` suffix

Profiling calls (`Call.profile op`) are quiet under `Debug.Off` (`Debug.Off.profileOff`), writing
only registers in `CycleAmbient` and preserving `CycleExecuteFrames.readinessDebug`
(`_EDSCR`, `BRBFCR_EL1`, `BRBTS_EL1`). Since `CycleAmbient ⊆ Exception.brbeFp` is disjoint from
`W` (`WriteFpOK W`), a profiling call cannot preserve `ExecInvW W sX`, but it unconditionally
preserves the weak invariant `ExecW sX` and never raises an exception:

* `profile_runOK_weak`: `ExecW sX u → RunOK (ExecW sX) (ExcTakenDone W sX) ((Call.profile op).run u)`
  for all 6 `ProfOp` constructors.
* `LateProf`: extends `Prog.Late` to allow `Call.profile` calls in the weak-mode suffix
  (covering `Branch/Address` and `IsbBody`, which issue two `Call.profile` calls in sequence with
  no subsequent raising call).
* `lateProf_runOK`: any `LateProf` suffix with `Writes ws (⊆ s3DataLocs)` and `DrawsSafe`
  preserves `ExecW sX` and takes no exception.
* `speInFlight_false_of_execInvW`: `ExecInvW W sX u → Register.SPESampleInFlight.get u.regs = false`
  (discharges the dead `speSetDataVA` / `speSampleExtendedLoadStore` branches via `Q`).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle
open IsaWitness.Std.UserView.CycleExecuteFrames
open IsaWitness.Std.Kit.Core.ObservationFrame

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-! ## Every `ProfOp` preserves `readinessDebug` (`_EDSCR`, `BRBFCR_EL1`, `BRBTS_EL1`) -/

theorem occLabel_rdbg_frame (site : Nat) :
    Preserves readinessDebug (PreSail.occLabel site : SailM ChoiceLabel) :=
  fun _ => rfl

set_option maxHeartbeats 500000 in
set_option maxRecDepth 2048 in
set_option isawitness.sourceFrame.projectionFacts "IsaWitness.Std.Cycle.Proof.occLabel_rdbg_frame" in
source_projection_frame speSetDataVA_rdbg_frame :
  (fun (va : BitVec 64) => SPESetDataVirtualAddress va) using readinessDebug

set_option maxRecDepth 20000 in
/-- Every `ProfOp` preserves `readinessDebug` (`_EDSCR`, `BRBFCR_EL1`, `BRBTS_EL1`) on an `Off` run. -/
theorem call_profile_readinessDebug_of_off {u t : IsaWitness.Std.State} (hOff : Debug.Off u)
    (op : ProfOp) (hrun : (Call.profile op).run u = .ok () t) :
    readinessDebug t = readinessDebug u := by
  cases op with
  | speBranch target bt cond taken =>
    have hspec := Debug.Off.speBranch_spec u hOff.speOff target bt cond taken
    simp only [Call.run, ProfOp.run] at hrun
    rw [hspec] at hrun
    repeat' (split at hrun)
    all_goals (injection hrun with _ hEq; subst hEq; rfl)
  | brbeBranch bt cond target =>
    have hspec := Debug.Off.brbe_spec u hOff.brbeOff bt cond target
    simp only [Call.run, ProfOp.run] at hrun
    rw [hspec] at hrun
    injection hrun with _ hEq
    subst hEq
    rfl
  | speSampleExtendedLoadStore ar ex at' l =>
    have hspec := Debug.Off.loadStore_spec u ar ex at' l
    simp only [Call.run, ProfOp.run] at hrun
    rw [hspec] at hrun
    repeat' (split at hrun)
    all_goals
      injection hrun with _ hEq
      subst hEq
      simp only [readinessDebug, Register._EDSCR, Register.BRBFCR_EL1, Register.BRBTS_EL1,
        Regs.ref_BitVec_32, Regs.ref_BitVec_64]
      rfl
  | speSetDataVA va =>
    exact success_projection readinessDebug _ (speSetDataVA_rdbg_frame va) u t () hrun
  | pmuEvent ev =>
    exact success_projection readinessDebug _ (pmu_readinessDebug ev) u t () hrun
  | speOnIsb pc =>
    have hspec := Debug.Off.speBranch_spec u hOff.speOff (BitVec.addInt pc 4) .BranchType_DIR false false
    simp only [Call.run, ProfOp.run_speOnIsb] at hrun
    rw [hspec] at hrun
    repeat' (split at hrun)
    all_goals (injection hrun with _ hEq; subst hEq; rfl)

/-! ## `profAmbient`: `CycleAmbient` without `._EDSCR` -/

private theorem cycleAmbient_eq_cons : CycleAmbient = .bBitVec_32 ._EDSCR :: profAmbient := rfl

private theorem profAmbient_pairwise :
    profAmbient.Pairwise (fun a b => UserView.LocAlg.overlap a b = false) := by
  decide

private theorem profAmbient_execFrame_disjoint :
    ∀ k ∈ execFrameLocs, ∀ l ∈ profAmbient, UserView.LocAlg.overlap k l = false := by
  decide +kernel

private theorem profAmbient_kmc_disjoint :
    ∀ k ∈ kmcLocs, ∀ l ∈ profAmbient, UserView.LocAlg.overlap k l = false := by
  decide +kernel

private theorem profAmbient_translation_disjoint :
    ∀ k ∈ ArchFacts.translationControlLocs, ∀ l ∈ profAmbient, UserView.LocAlg.overlap k l = false := by
  decide +kernel

private theorem profAmbient_it_disjoint :
    ∀ l ∈ profAmbient, UserView.LocAlg.overlap (.field .ShouldAdvanceIT) l = false := by
  decide +kernel

private theorem profAmbient_nonSec_disjoint :
    ∀ k ∈ ([.field .FeatureImpl, .bBitVec_64 .SCR_EL3] : List Loc),
      ∀ l ∈ profAmbient, UserView.LocAlg.overlap k l = false := by
  decide +kernel

private theorem copy_edscr_self {a b : Regs}
    (h : b.bank_BitVec_32 ._EDSCR = a.bank_BitVec_32 ._EDSCR) :
    Loc.copy (.bBitVec_32 ._EDSCR) a b = b := by
  cases b
  simp only [Loc.copy] at h ⊢
  congr 1
  funext k
  by_cases hk : k = ._EDSCR
  · subst hk; simp only [RegMap.set, ↓reduceIte, h]
  · simp only [RegMap.set, hk, ↓reduceIte]

private theorem execW_of_profAmbient {sX u t : IsaWitness.Std.State}
    (hW : ExecW sX u) (hmem : t.mem = u.mem) (htags : t.tags = u.tags) (hev : t.events = u.events)
    (hrest : Footprint.restore CycleAmbient u.regs t.regs = u.regs)
    (hdbg : readinessDebug t = readinessDebug u) :
    ExecW sX t := by
  have hedscr : t.regs.bank_BitVec_32 ._EDSCR = u.regs.bank_BitVec_32 ._EDSCR :=
    congrArg Prod.fst hdbg
  have hprof : profAmbient.restore u.regs t.regs = u.regs := by
    rw [cycleAmbient_eq_cons] at hrest
    simpa only [Footprint.restore, List.foldl_cons, copy_edscr_self hedscr] using hrest
  let g : Regs → Regs := fun r => profAmbient.restore t.regs r
  have hfr : profAmbient.Frames g := by
    intro r
    change profAmbient.restore r (profAmbient.restore t.regs r) = r
    rw [Exception.restore_restore profAmbient profAmbient_pairwise r t.regs r,
      Exception.restore_self profAmbient r]
  have hgu : g u.regs = t.regs := by
    change profAmbient.restore t.regs u.regs = t.regs
    rw [← hprof, Exception.restore_restore profAmbient profAmbient_pairwise t.regs u.regs t.regs,
      Exception.restore_self profAmbient t.regs]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hW
  have dis : ∀ {ls : List Loc}, (∀ k ∈ ls, ∀ l ∈ profAmbient, UserView.LocAlg.overlap k l = false) →
      Agree ls u.regs t.regs := fun hd k hk => by
    rw [← hgu]
    exact UserView.LocAlg.agreeAt_symm (UserView.LocAlg.frames_unchanged hfr (hd k hk) u.regs)
  have h1' : CycleExecReady t := by
    have hStepT : StepReady t := stepReady_of_quiet h1.1 hmem htags hev hrest hdbg
    have hAgNS := dis profAmbient_nonSec_disjoint
    have hFI : t.regs.FeatureImpl = u.regs.FeatureImpl := by
      have h := congrArg (fun q : Regs => q.FeatureImpl) (hAgNS (.field .FeatureImpl) (by simp))
      simpa only [Loc.copy] using h.symm
    have hSCR : t.regs.bank_BitVec_64 .SCR_EL3 = u.regs.bank_BitVec_64 .SCR_EL3 :=
      (agree_b64 hAgNS .SCR_EL3 (by simp)).symm
    have hNST : NonSecureCycle t.regs := by
      obtain ⟨hRme, hEl3, hNs⟩ := h1.2
      refine ⟨?_, ?_, ?_⟩
      · simpa only [featureAt, hFI] using hRme
      · simpa only [Regime.haveEL, featureAt, hFI] using hEl3
      · simpa only [Register.SCR_EL3, Regs.ref_BitVec_64, hSCR] using hNs
    exact ⟨hStepT, hNST⟩
  have h2' : ExecFrame t.regs := by
    rw [← hgu]
    exact execFrame_frames_disjoint profAmbient g hfr profAmbient_execFrame_disjoint u.regs h2
  have h3' : KernelMaintainedCfg t.regs := kmc_of_agree (dis profAmbient_kmc_disjoint) h3
  have h4' : Register.ShouldAdvanceIT.get t.regs = false := by
    have a := dis (ls := [.field .ShouldAdvanceIT]) (by simpa using profAmbient_it_disjoint)
    have h := congrArg (fun q : Regs => q.ShouldAdvanceIT) (a _ (List.mem_singleton_self _))
    simp only [Loc.copy] at h
    rw [show Register.ShouldAdvanceIT.get t.regs = Register.ShouldAdvanceIT.get u.regs from h.symm]
    exact h4
  have h5' : ∀ va, Translate.cfgAt t va = Translate.cfgAt sX va := fun va => by
    rw [← h5 va]
    have hreg : Translate.cfgAt t va = Translate.cfgAt { u with regs := t.regs } va :=
      (Translate.Proof.cfgAt_regs_only t { u with regs := t.regs } va rfl).symm
    rw [hreg]
    exact ArchFacts.cfgAtControlLocal u _ va (dis profAmbient_translation_disjoint)
  have h6' : Cycle.TakenInv sX t := Cycle.takenInv_congr hmem htags h6
  exact ⟨h1', h2', h3', h4', h5', h6'⟩

/-! ## `profile_runOK_weak` (all 6 `ProfOp` constructors) -/

/-- Every profiling call (`Call.profile op`) succeeds and preserves `ExecW sX` from any weak state. -/
theorem profile_runOK_weak {W : Footprint} {sX u : IsaWitness.Std.State}
    (hW : ExecW sX u) (op : ProfOp) :
    RunOK (ExecW sX) (ExcTakenDone W sX) ((Call.profile op).run u) := by
  obtain ⟨t, hrun, hmem, htags, hev, _, hrest⟩ :=
    Debug.Off.profileOff u op hW.1.1.off hW.1.1.user
  have hdbg : readinessDebug t = readinessDebug u :=
    call_profile_readinessDebug_of_off hW.1.1.off op (by simpa only [Call.run] using hrun)
  simpa only [Call.run, hrun, RunOK] using execW_of_profAmbient hW hmem htags hev hrest hdbg

/-- `ExecInvW` implies `SPESampleInFlight = false` (discharges dead `speSetDataVA` /
`speSampleExtendedLoadStore` branches via `Q`). -/
theorem speInFlight_false_of_execInvW {W : Footprint} {sX u : IsaWitness.Std.State}
    (hI : ExecInvW W sX u) : Register.SPESampleInFlight.get u.regs = false :=
  hI.1.1.1.1.off.speIdle

/-! ## `LateProf`: weak-mode suffix allowing `Call.profile` -/

theorem lateProf_of_late {p : Prog} (h : p.Late) : LateProf p := by
  refine ⟨?_, h.2⟩
  have hc := h.1
  clear h
  induction p with
  | done => exact .done
  | setRegs _ _ _ _ ih => cases hc with | setRegs hc => exact .setRegs (ih hc)
  | bump _ _ ih => cases hc with | bump hc => exact .bump (ih hc)
  | skip _ _ ih => cases hc with | skip hc => exact .skip (ih hc)
  | peek _ _ ih => cases hc with | peek hc => exact .peek fun v => ih v (hc v)
  | choose _ _ _ ih => cases hc with | choose hc => exact .choose fun v => ih v (hc v)
  | test _ _ _ iht ihe => cases hc with | test hct hce => exact .test (iht hct) (ihe hce)
  | call _ _ _ => cases hc with | call hk _ => exact False.elim (List.not_mem_nil (hk default))
  | raise _ => exact .raise

private theorem execW_skipState {sX : IsaWitness.Std.State} :
    ∀ (sites : List Nat) (u : IsaWitness.Std.State), ExecW sX u → ExecW sX (skipState sites u)
  | [], _, hu => hu
  | _ :: ks, u, hu => execW_skipState ks _ (execW_same (s := u) rfl rfl rfl hu)

/-- Any `LateProf` suffix with `Writes ws (⊆ s3DataLocs)` and `DrawsSafe` preserves `ExecW sX`. -/
theorem lateProf_runOK {W : Footprint} {sX : IsaWitness.Std.State} {ws : List Loc}
    (hws : ∀ l ∈ ws, l ∈ s3DataLocs) (p : Prog) (hL : LateProf p) (hW : p.Writes ws)
    (hD : p.DrawsSafe) : ∀ u, ExecW sX u → RunOK (ExecW sX) (ExcTakenDone W sX) (p.run u) := by
  induction p with
  | done => intro u hu; exact hu
  | setRegs g fp fr k ih =>
    intro u hu
    cases hW with | setRegs hfp hWk =>
    cases hL.1 with | setRegs hCk =>
    cases hL.2 with | setRegs hRk =>
    exact ih ⟨hCk, hRk⟩ hWk (Prog.DrawsSafe.setRegs_iff.1 hD) _
      (execW_set g fp (fun l hl => hws l (hfp l hl)) fr u hu)
  | bump site k ih =>
    intro u hu
    cases hW with | bump hWk =>
    cases hL.1 with | bump hCk =>
    cases hL.2 with | bump hRk =>
    rw [Prog.run_bump]
    exact ih ⟨hCk, hRk⟩ hWk (Prog.DrawsSafe.bump_iff.1 hD) _ (execW_same (s := u) rfl rfl rfl hu)
  | skip ks k ih =>
    intro u hu
    cases hW with | skip hWk =>
    cases hL.1 with | skip hCk =>
    cases hL.2 with | skip hRk =>
    rw [Prog.run_skip]
    exact ih ⟨hCk, hRk⟩ hWk (Prog.DrawsSafe.skip_iff.1 hD) _ (execW_skipState (ks u.regs) u hu)
  | peek f k ih =>
    intro u hu
    cases hW with | peek hWk =>
    cases hL.1 with | peek hCk =>
    cases hL.2 with | peek hRk =>
    exact ih (f u.regs) ⟨hCk _, hRk _⟩ (hWk _) (Prog.DrawsSafe.peek_iff.1 hD _) u hu
  | choose site u_undef k ih =>
    intro u hu
    cases hW with | choose hWk =>
    cases hL.1 with | choose hCk =>
    cases hL.2 with | choose hRk =>
    rw [Prog.run_choose]
    have hDu := Prog.DrawsSafe.choose_iff.1 hD
    have ht : ExecW sX (bumpState site u) := execW_same (s := u) rfl rfl rfl hu
    obtain ⟨v, hv⟩ := undef_pure u_undef hDu.1 (nextLabel site u) (bumpState site u)
    rw [hv]
    exact ih v ⟨hCk v, hRk v⟩ (hWk v) (hDu.2 v) _ ht
  | test cond t e iht ihe =>
    intro u hu
    cases hW with | test hWt hWe =>
    cases hL.1 with | test hCt hCe =>
    cases hL.2 with | test hRt hRe =>
    rw [Prog.run_test]
    have hDte := Prog.DrawsSafe.test_iff.1 hD
    split
    · exact iht ⟨hCt, hRt⟩ hWt hDte.1 u hu
    · exact ihe ⟨hCe, hRe⟩ hWe hDte.2 u hu
  | call c k ih =>
    intro u hu
    cases hW with | call hWk =>
    cases hL.1 with | call hkind hCk =>
    cases hL.2 with | call hRk =>
    rw [Prog.run_call]
    have hk := hkind u
    simp only [List.mem_singleton] at hk
    have hcall : RunOK (ExecW sX) (ExcTakenDone W sX) ((c u).run u) := by
      cases hcu : c u with
      | profile op => exact profile_runOK_weak hu op
      | mem m => rw [hcu] at hk; cases m <;> cases hk
      | exc e => rw [hcu] at hk; cases e <;> cases hk
      | sys op => rw [hcu] at hk; cases op <;> cases hk
      | userSys op => rw [hcu] at hk; cases op <;> cases hk
      | _ => rw [hcu] at hk; cases hk
    cases h : (c u).run u with
    | ok v t =>
      rw [h] at hcall
      exact ih v ⟨hCk v, hRk v⟩ (hWk v) (Prog.DrawsSafe.call_iff.1 hD v) t hcall
    | error e t =>
      rw [h] at hcall
      cases e <;> exact hcall
  | raise e =>
    intro u hu
    cases hL.2 with | raise hrk =>
    rw [Prog.run_raise]
    exact runOK_lateRaise (e u) u (hrk u) hu

/-! ## Non-vacuous witness -/

/-- Non-vacuous witness exercising `profile_runOK_weak` on `execInv_pilot` for both `brbeBranch`
and `speBranch` in sequence (the `Branch/Address` pattern). -/
theorem s3_profileWeak_sat :
    ∃ sX : IsaWitness.Std.State,
      RunOK (ExecW sX) (ExcTakenDone [.bInt .SEE] sX)
        ((Prog.call (fun _ => .profile (.brbeBranch .BranchType_DIR false 0#64)) fun _ =>
          Prog.call (fun _ => .profile (.speBranch 0#64 .BranchType_DIR false true)) fun _ =>
            .done).run sX) := by
  obtain ⟨sX, hExec⟩ := execInv_pilot
  refine ⟨sX, lateProf_runOK (ws := []) (fun _ h => by cases h) _ ?_ ?_ ?_ sX hExec.1⟩
  · exact ⟨.call (by simp [Call.kind]) fun _ => .call (by simp [Call.kind]) fun _ => .done,
      .call fun _ => .call fun _ => .done⟩
  · exact .call fun _ => .call fun _ => .done
  · exact Prog.DrawsSafe.call_iff.2 fun _ => Prog.DrawsSafe.call_iff.2 fun _ => Prog.DrawsSafe.done


end

end IsaWitness.Std.Cycle.Proof
