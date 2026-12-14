/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryCuts
public import IsaWitness.ModelIface.Core.Interface.ModelFactsAdd.PairReads
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryIesbObserved
import IsaWitness.ModelIface.Arch.Exception.Internal.EntryReportRuns
import IsaWitness.ModelIface.Arch.Exception.Internal.EntryPostRuns
import IsaWitness.ModelIface.Arch.Exception.Internal.EntryHeadRuns
import IsaWitness.ModelIface.Arch.Exception.Internal.EntrySveFrame
import IsaWitness.ModelIface.Arch.Exception.Internal.EntrySaveFrame
import IsaWitness.ModelIface.Arch.Exception.Internal.EntryVectorOffsetFrame
import IsaWitness.ModelIface.Arch.Exception.Internal.EntrySpsrFrame
import IsaWitness.ModelIface.Arch.Exception.Internal.EntryPostPstate
import IsaWitness.ModelIface.Arch.Exception.Internal.RdFrames
import IsaWitness.ModelIface.Arch.Exception.Internal.EntryLiveness

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.Exception
open IsaWitness.Std.Exception.Iesb
open IsaWitness.Std.Kit.Core.ObservationFrame

namespace IsaWitness.ModelIface.Arch.S3El3Traps
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

private def edscrP (s : State) : BitVec 32 := s.regs.bank_BitVec_32 ._EDSCR

private theorem edscr_of_restore {fp : Footprint} {α : Type} {m : SailM α}
    (hnot : Loc.bBitVec_32 ._EDSCR ∉ fp)
    (hpres : Preserves (fun st => fp.restore default st.regs) m)
    {s t : State} {v : α} (hrun : m s = .ok v t) : edscrP t = edscrP s := by
  have h1 := hpres s
  rw [hrun] at h1
  have hget := congrArg (fun r : Regs => r.bank_BitVec_32 ._EDSCR) h1
  dsimp only [stateOf] at hget
  have haux : ∀ (l : Footprint) (r1 r2 : Regs), Loc.bBitVec_32 ._EDSCR ∉ l →
      (l.restore r1 r2).bank_BitVec_32 ._EDSCR = r2.bank_BitVec_32 ._EDSCR := by
    intro l
    induction l with
    | nil => intro _ _ _; rfl
    | cons x xs ih =>
      intro r1 r2 hmem
      rw [IsaWitness.Std.Exception.restore_cons]
      have hx : x ≠ Loc.bBitVec_32 ._EDSCR := fun eq => hmem (eq ▸ List.mem_cons_self)
      have hxs : Loc.bBitVec_32 ._EDSCR ∉ xs := fun m => hmem (List.mem_cons_of_mem _ m)
      rw [ih r1 (x.copy r1 r2) hxs]
      cases x with
      | bBitVec_32 k =>
        have hk : k ≠ ._EDSCR := fun eq => hx (congrArg Loc.bBitVec_32 eq)
        simp [Loc.copy, RegMap.set, hk, Ne.symm hk]
      | field f => cases f <;> rfl
      | _ => rfl
  rw [haux fp default t.regs hnot, haux fp default s.regs hnot] at hget
  exact hget

private theorem assert_edscr (b : Bool) (msg : String) :
    Preserves edscrP (ArmFull.assert b msg) := by cases b <;> intro s <;> rfl

private theorem isSecureEL2_edscr : Preserves edscrP (IsSecureEL2Enabled ()) := by
  intro s
  rw [IsaWitness.Std.Regime.isSecureEL2Enabled_run]
  simp only [stateOf, edscrP, IsaWitness.Std.Regime.isSecureEL2Enabled_regs]

private theorem ec_edscr (x : Exception) (el : BitVec 2) :
    Preserves edscrP (AArch64_ExceptionClass x el) := by
  have hA32 : Preserves edscrP (UsingAArch32 ()) := fun s => by rw [usingAArch32_stateOf]
  have hUnr : Preserves edscrP (Unreachable ()) := fun _ => rfl
  unfold AArch64_ExceptionClass
  cases x <;>
  (simp only [Bind.bind]
   repeat' first
     | with_reducible refine bind_preserves _ _ _ ?_ ?_
     | with_reducible refine ite_preserves _ _ _ _ ?_ ?_
     | with_reducible exact hA32
     | with_reducible exact hUnr
     | with_reducible exact assert_edscr _ _
     | solve | intro s; with_reducible rfl
     | intro value
   all_goals rfl)

private theorem pfarSet_edscr (el : BitVec 2) (v : BitVec 64) :
    Preserves edscrP (PFAR_set el v) := by
  unfold PFAR_set
  refine bind_preserves _ _ _ ?_ (fun _ => ?_)
  · refine bind_preserves _ _ _ (fun _ => rfl) (fun _ => ?_)
    refine ite_preserves _ _ _ _ (fun _ => rfl) ?_
    exact bind_preserves _ _ _ (fun _ => rfl) (fun _ _ => rfl)
  · refine bind_preserves _ _ _ (assert_edscr _ _) (fun _ => ?_)
    refine ite_preserves _ _ _ _ (fun _ => rfl) ?_
    refine ite_preserves _ _ _ _ (fun _ => rfl) ?_
    refine ite_preserves _ _ _ _ (fun _ => rfl) ?_
    intro s; rfl

private theorem esrSet_edscr (el : BitVec 2) (v : BitVec 64) : Preserves edscrP (ESR_set el v) := by
  intro s; unfold ESR_set
  repeat' (split <;> try rfl)
  all_goals rfl

private theorem farSet_edscr (el : BitVec 2) (v : BitVec 64) : Preserves edscrP (FAR_set el v) := by
  intro s; unfold FAR_set
  repeat' (split <;> try rfl)
  all_goals rfl

private theorem report_edscr (el : BitVec 2) (e : ExceptionRecord) :
    Preserves edscrP (AArch64_ReportException e el) := by
  have hSec : Preserves edscrP (CurrentSecurityState ()) :=
    fun s => congrArg (fun r : Regs => r.bank_BitVec_32 ._EDSCR) (currentSecurity_regs s)
  unfold AArch64_ReportException
  simp only [Bind.bind]
  repeat' first
    | with_reducible refine bind_preserves _ _ _ ?_ ?_
    | with_reducible refine ite_preserves _ _ _ _ ?_ ?_
    | with_reducible exact ec_edscr _ _
    | with_reducible exact isSecureEL2_edscr
    | with_reducible exact hSec
    | with_reducible exact pfarSet_edscr _ _
    | with_reducible exact esrSet_edscr _ _
    | with_reducible exact farSet_edscr _ _
    | with_reducible exact assert_edscr _ _
    | solve | intro s; with_reducible rfl
    | intro value
  all_goals rfl

private theorem speException_edscr (target : BitVec 64) :
    Preserves edscrP (SPEBranch target .BranchType_EXCEPTION false true) := by
  have hProf : Preserves edscrP (StatisticalProfilingEnabled ()) :=
    fun s => congrArg (fun r : Regs => r.bank_BitVec_32 ._EDSCR) (profilingEnabled_regs s)
  have hSec : Preserves edscrP (CurrentSecurityState ()) :=
    fun s => congrArg (fun r : Regs => r.bank_BitVec_32 ._EDSCR) (currentSecurity_regs s)
  simp only [SPEBranch, SPEBranch__1, Bind.bind, ite_true]
  repeat' first
    | with_reducible refine bind_preserves _ _ _ ?_ ?_
    | with_reducible refine ite_preserves _ _ _ _ ?_ ?_
    | with_reducible exact hProf
    | with_reducible exact hSec
    | with_reducible exact assert_edscr _ _
    | solve | intro s; with_reducible rfl
    | split
    | intro value
  all_goals rfl

private theorem exceptionBranch_edscr (target : BitVec 64) :
    Preserves edscrP (BranchTo target .BranchType_EXCEPTION false) := by
  have l32 : (BitVec.length target == 32) = false := rfl
  have l64 : (BitVec.length target == 64) = true := rfl
  have hb : (BranchType.BranchType_EXCEPTION == BranchType.BranchType_DIR ||
      (BranchType.BranchType_EXCEPTION == BranchType.BranchType_INDIR ||
        (BranchType.BranchType_EXCEPTION == BranchType.BranchType_DIRCALL ||
          (BranchType.BranchType_EXCEPTION == BranchType.BranchType_INDCALL ||
            BranchType.BranchType_EXCEPTION == BranchType.BranchType_RET)))) = false := by decide
  simp only [BranchTo, Sail.BitVec.length, l32, l64, hb, Bool.and_false, Bool.false_eq_true,
    ite_false, ite_true, bind_assoc, pure_bind]
  have hBA (va : BitVec 64) (el : BitVec 2) : Preserves edscrP (AArch64_BranchAddr va el) :=
    fun s => congrArg (fun r : Regs => r.bank_BitVec_32 ._EDSCR)
      (congrArg Prod.fst (branchAddr_rmte va el s))
  have hA32 : Preserves edscrP (UsingAArch32 ()) := fun s => by rw [usingAArch32_stateOf]
  simp only [Bind.bind]
  repeat' first
    | with_reducible refine bind_preserves _ _ _ ?_ ?_
    | with_reducible refine ite_preserves _ _ _ _ ?_ ?_
    | with_reducible exact hBA _ _
    | with_reducible exact hA32
    | with_reducible exact assert_edscr _ _
    | with_reducible exact speException_edscr _
    | solve | intro s; with_reducible rfl
    | intro value
  all_goals rfl

private theorem sctlrCurrent_regs : Preserves (fun s : State => s.regs) (SCTLR_read__1 ()) := by
  intro s
  by_cases he : s.regs.PSTATE.EL = EL0
  · have hr := s1Regime0_cases s
    have hn : (s1Regime0 s).1 ≠ EL0 := by rcases hr with h | h | h <;> rw [h] <;> decide
    simp only [SCTLR_read__1, S1TranslationRegime__1, Bind.bind, EStateM.bind,
      show readReg Register.PSTATE s = .ok s.regs.PSTATE s from rfl, he,
      s1Regime0_run, sctlr_entry_run _ _ hn, stateOf]
    exact IsaWitness.Std.Regime.s1Regime0_regs s
  · rw [sctlr_current_entry_eq _ s rfl he, sctlr_entry_run _ s he]
    rfl

private theorem post5_edscr (el : BitVec 2) (r : ExceptionRecord) (ret : BitVec 64)
    (off vo : Int) (spsr : BitVec 64) :
    Preserves edscrP (post5 el r ret off false false vo spsr) := by
  rw [post5_split, p5R_split]
  have hp_p5N : ∀ b, Preserves edscrP (p5N b) := by
    intro b; cases b
    · intro s; rfl
    · unfold p5N; simp only [ite_true]
      refine bind_preserves edscrP _ _ (fun _ => rfl) fun _ =>
        bind_preserves edscrP _ _
          (fun s => congrArg (fun r : Regs => r.bank_BitVec_32 ._EDSCR) (sctlrCurrent_regs s))
          fun _ _ => rfl
  have hp_p5M : Preserves edscrP (p5M false) := by
    unfold p5M
    simp only [Bool.false_eq_true, ite_false, Bind.bind]
    repeat' first
      | with_reducible refine bind_preserves edscrP _ _ ?_ ?_
      | solve | intro s; with_reducible rfl
      | intro value
    all_goals rfl
  have hp_p5P : ∀ c, Preserves edscrP (p5P c) := by
    intro c; cases c <;> intro s <;> rfl
  have hp_sctlr : Preserves edscrP (SCTLR_read__1 ()) :=
    fun s => congrArg (fun r : Regs => r.bank_BitVec_32 ._EDSCR) (sctlrCurrent_regs s)
  have hp_tail : Preserves edscrP pstateTail := by
    unfold pstateTail
    simp only [Bind.bind, HaveUAOExt, HaveBTIExt, HaveSSBSExt, HaveMTEExt]
    repeat' first
      | with_reducible refine bind_preserves edscrP _ _ ?_ ?_
      | with_reducible refine ite_preserves edscrP _ _ _ ?_ ?_
      | with_reducible exact fun s => by simp [IsaWitness.Std.feature_run]
      | with_reducible exact hp_sctlr
      | solve | intro s; with_reducible rfl
      | intro value
    all_goals rfl
  have hp_vec : Preserves edscrP (vecTail vo) := by
    unfold vecTail
    exact bind_preserves edscrP _ _
      (fun s => congrArg (fun r : Regs => r.bank_BitVec_32 ._EDSCR) (vbarCurrent_regs s))
      fun _ => exceptionBranch_edscr _
  exact bind_preserves edscrP _ _ (fun _ => rfl) fun _ =>
    bind_preserves edscrP _ _
      (fun s => congrArg (fun r : Regs => r.bank_BitVec_32 ._EDSCR)
        (congrArg Prod.fst (nmi_rmte el s))) fun b =>
    bind_preserves edscrP _ _ (hp_p5N b) fun _ =>
    bind_preserves edscrP _ _ hp_p5M fun _ =>
    bind_preserves edscrP _ _
      (fun s => congrArg (fun r : Regs => r.bank_BitVec_32 ._EDSCR)
        (congrArg Prod.fst (pan_rmte s))) fun c =>
    bind_preserves edscrP _ _ (hp_p5P c) fun _ =>
    bind_preserves edscrP _ _ hp_tail fun _ => hp_vec

private theorem reportFp_no_feat (el : BitVec 2) (hel : el = 1#2 ∨ el = 2#2 ∨ el = 3#2) :
    Loc.field .FeatureImpl ∉ reportFootprint el := by
  rcases hel with rfl | rfl | rfl <;> decide

private theorem saveFp_no_edscr (el : BitVec 2) (hel : el = 1#2 ∨ el = 2#2 ∨ el = 3#2) :
    Loc.bBitVec_32 ._EDSCR ∉ saveFootprint el := by
  rcases hel with rfl | rfl | rfl <;> decide

private theorem report_frame_el (el : BitVec 2) (hel : el = 1#2 ∨ el = 2#2 ∨ el = 3#2)
    (rec : ExceptionRecord) :
    Preserves (fun s : State => (reportFootprint el).restore default s.regs)
      (AArch64_ReportException rec el) := by
  rcases hel with rfl | rfl | rfl
  · exact report_frame1 rec
  · exact report_frame2 rec
  · exact report_frame3 rec

private theorem el_ne0_123 (el : BitVec 2) (hel : el = 1#2 ∨ el = 2#2 ∨ el = 3#2) :
    el ≠ 0#2 := by
  rcases hel with rfl | rfl | rfl <;> decide

/-- `_EDSCR` preservation across `AArch64_TakeException el` (`el ∈ {1,2,3}`) when
`FEAT_BRBE = false`. -/
theorem takeException_preserves_edscr
    (el : BitVec 2) (hel : el = 1#2 ∨ el = 2#2 ∨ el = 3#2)
    (rec : ExceptionRecord) (ret : BitVec 64) (off : Int)
    (s t : State) (hc : Iesb.EntryCtx el s) (hq : CatchQuiet s)
    (hNoBrbe : featureAt s.regs .FEAT_BRBE = false)
    (hrun : AArch64_TakeException el rec ret off s =
      .error (.User (.Error_ExceptionTaken ())) t) :
    Register._EDSCR.get t.regs = Register._EDSCR.get s.regs := by
  obtain ⟨s2, u, w, hr, hm, hs, same⟩ :=
    Iesb.takeException_segment el rec ret off s t hc hq (.Error_ExceptionTaken ()) hrun
  have path : EntrySeg2 el rec ret off s (.Error_ExceptionTaken ()) w := ⟨s2, u, hr, hm, hs⟩
  obtain ⟨s2', u', vo, u3, spsr, u3', rec', u4, u5, u6,
      hs2', hu', hu3, hu3', -, h4, h5, h6, hw6, -, -⟩ :=
    takeException_cuts_of_segment el rec ret off s hc hq (.Error_ExceptionTaken ()) w path
  have h1 : edscrP u' = edscrP s2' := edscr_of_restore (by decide) (mz_sve el) hu'
  have h2 : edscrP u3 = edscrP u' := by
    have hvo := voBlock_regs el off u'; rw [hu3] at hvo
    exact congrArg (fun r : Regs => r.bank_BitVec_32 ._EDSCR) hvo
  have h3 : edscrP u3' = edscrP u3 := by
    have hsp := spsrBlock_regs el rec u3; rw [hu3'] at hsp
    exact congrArg (fun r : Regs => r.bank_BitVec_32 ._EDSCR) hsp
  have hBrbe3 : featureAt u3'.regs .FEAT_BRBE = false := by
    have hsve := sve_controls el s2' u' hu'
    have hvo := voBlock_regs el off u'; rw [hu3] at hvo
    have hsp := spsrBlock_regs el rec u3; rw [hu3'] at hsp
    have hcEq : elCtrls u3'.regs = elCtrls s.regs := by
      have h3u : u3'.regs = u'.regs := hsp.trans hvo
      rw [h3u, hsve, hs2']
    have hF : u3'.regs.FeatureImpl = s.regs.FeatureImpl :=
      (Prod.mk.inj hcEq).1
    simpa only [featureAt, hF] using hNoBrbe
  have h4' : edscrP u4 = edscrP u3' := by
    unfold seg4pre at h4
    split at h4
    · cases hrep : AArch64_ReportException rec' el u3' with
      | error e st => simp [bind, EStateM.bind, hrep] at h4
      | ok v1 st1 =>
        simp only [bind, EStateM.bind, hrep] at h4
        have hrEd : edscrP st1 = edscrP u3' := by
          have hp := report_edscr el rec' u3'; rw [hrep] at hp; exact hp
        have hBrbe1 : featureAt st1.regs .FEAT_BRBE = false := by
          have hF : st1.regs.FeatureImpl = u3'.regs.FeatureImpl := by
            have hr := report_frame_el el hel rec' u3'; rw [hrep] at hr
            have hnot : Loc.field .FeatureImpl ∉ reportFootprint el := reportFp_no_feat el hel
            have hget := congrArg (fun r : Regs => r.FeatureImpl) hr
            dsimp only [stateOf] at hget
            have haux : ∀ (l : Footprint) (r1 r2 : Regs), Loc.field .FeatureImpl ∉ l →
                (l.restore r1 r2).FeatureImpl = r2.FeatureImpl := by
              intro l; induction l with
              | nil => intro _ _ _; rfl
              | cons x xs ih =>
                intro r1 r2 hmem
                rw [IsaWitness.Std.Exception.restore_cons]
                have hx : x ≠ Loc.field .FeatureImpl := fun eq => hmem (eq ▸ List.mem_cons_self)
                have hxs : Loc.field .FeatureImpl ∉ xs := fun m => hmem (List.mem_cons_of_mem _ m)
                rw [ih r1 (x.copy r1 r2) hxs]
                cases x with
                | field f => cases f <;> first | rfl | exact (hx rfl).elim
                | _ => rfl
            rw [haux _ default st1.regs hnot, haux _ default u3'.regs hnot] at hget
            exact hget
          simpa only [featureAt, hF] using hBrbe3
        have hbrbeRun : HaveBRBExt () st1 = .ok false st1 := by
          unfold HaveBRBExt; rw [IsaWitness.Std.feature_run, hBrbe1]
        simp only [hbrbeRun, Bool.false_eq_true, ↓reduceIte, pure, EStateM.pure,
          EStateM.Result.ok.injEq] at h4
        rw [← h4.2, hrEd]
    · have hbrbeRun : HaveBRBExt () u3' = .ok false u3' := by
        unfold HaveBRBExt; rw [IsaWitness.Std.feature_run, hBrbe3]
      simp only [bind, EStateM.bind, hbrbeRun, Bool.false_eq_true, ↓reduceIte, pure, EStateM.pure,
        EStateM.Result.ok.injEq] at h4
      rw [← h4.2]
  have hnot_save : Loc.bBitVec_32 ._EDSCR ∉ saveFootprint el := saveFp_no_edscr el hel
  have h5' : edscrP u5 = edscrP u4 :=
    edscr_of_restore hnot_save
      (head5_save el (el_ne0_123 el hel) rec' ret off false vo spsr) h5
  have h6' : edscrP u6 = edscrP u5 := by
    have hp := post5_edscr el rec' ret off vo spsr u5; rw [h6] at hp; exact hp
  have htregs : t.regs = u6.regs := (congrArg Prod.fst same).trans hw6
  change edscrP t = edscrP s
  rw [show edscrP t = edscrP u6 by simp only [edscrP, htregs], h6', h5', h4', h3, h2, h1,
      show edscrP s2' = edscrP s by simp only [edscrP, hs2']]

/-- `_EDSCR` preservation across `AArch64_TakeException 3#2` when `FEAT_BRBE = false`. -/
theorem takeException3_preserves_edscr
    (rec : ExceptionRecord) (ret : BitVec 64) (off : Int)
    (s t : State) (hc : Iesb.EntryCtx 3#2 s) (hq : CatchQuiet s)
    (hNoBrbe : featureAt s.regs .FEAT_BRBE = false)
    (hrun : AArch64_TakeException 3#2 rec ret off s =
      .error (.User (.Error_ExceptionTaken ())) t) :
    Register._EDSCR.get t.regs = Register._EDSCR.get s.regs :=
  takeException_preserves_edscr 3#2 (Or.inr (Or.inr rfl)) rec ret off s t hc hq hNoBrbe hrun

end IsaWitness.ModelIface.Arch.S3El3Traps
