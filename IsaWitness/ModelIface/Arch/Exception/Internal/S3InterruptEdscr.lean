/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.Entry
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryCuts
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntrySaveFrame
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntrySveFrame
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryVectorOffsetFrame
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntrySpsrFrame
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryBranchReads
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryProfileReads
public import IsaWitness.ModelIface.Arch.Exception.Internal.PcFrames
public import IsaWitness.ModelIface.Arch.Exception.Internal.A64Tail
public import IsaWitness.ModelIface.Arch.Exception.Internal.RdFrames
public import IsaWitness.ModelIface.Arch.Exception.Internal.Post5Split
public import IsaWitness.ModelIface.Arch.Exception.Internal.Post5Reads
public import IsaWitness.ModelIface.Arch.Exception.Internal.ReportAt
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryPostPstate
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryIesbObserved
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryIesbSuffix
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SourceLoopFrames

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Exception.Iesb
open IsaWitness.Std.Kit.Core.ObservationFrame
open IsaWitness.Std.UserView.LocAlg
open IsaWitness.Std.Regime

namespace IsaWitness.ModelIface.Arch.S3Interrupt

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

private abbrev edscrP (s : State) : BitVec 32 := s.regs.bank_BitVec_32 ._EDSCR

private theorem edscr_of_restore {fp : Footprint} (hnot : Loc.bBitVec_32 ._EDSCR ∉ fp)
    {α : Type} {act : SailM α} (hpres : Preserves (fun s : State => fp.restore default s.regs) act)
    {s t : State} {v : α} (hrun : act s = .ok v t) :
    edscrP t = edscrP s := by
  have h := hpres s
  rw [hrun] at h
  dsimp only [stateOf] at h
  have hget := congrArg (fun r : Regs => r.bank_BitVec_32 ._EDSCR) h
  have haux : ∀ (l : Footprint) (r1 r2 : Regs), Loc.bBitVec_32 ._EDSCR ∉ l →
      (l.restore r1 r2).bank_BitVec_32 ._EDSCR = r2.bank_BitVec_32 ._EDSCR := by
    intro l
    induction l with
    | nil => intro _ _ _; rfl
    | cons x xs ih =>
      intro r1 r2 hmem
      rw [Exception.restore_cons]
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

/-! ## Part 1: Unconditional `_EDSCR` preservation across `AArch64_TakeException` -/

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

private theorem pfarSet_edscr (el : BitVec 2) (v : BitVec 64) : Preserves edscrP (PFAR_set el v) :=
  by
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

private theorem report1_edscr (e : ExceptionRecord) : Preserves edscrP (reportAt1 e) := by
  have hSec : Preserves edscrP (CurrentSecurityState ()) :=
    fun s => congrArg (fun r : Regs => r.bank_BitVec_32 ._EDSCR) (currentSecurity_regs s)
  unfold reportAt1
  simp only [Bind.bind]
  repeat' first
    | with_reducible refine bind_preserves _ _ _ ?_ ?_
    | with_reducible refine ite_preserves _ _ _ _ ?_ ?_
    | with_reducible exact ec_edscr _ _
    | with_reducible exact isSecureEL2_edscr
    | with_reducible exact hSec
    | with_reducible exact pfarSet_edscr _ _
    | with_reducible exact assert_edscr _ _
    | solve | intro s; with_reducible rfl
    | intro value
  all_goals rfl

private theorem report2_edscr (e : ExceptionRecord) : Preserves edscrP (reportAt2 e) := by
  have hSec : Preserves edscrP (CurrentSecurityState ()) :=
    fun s => congrArg (fun r : Regs => r.bank_BitVec_32 ._EDSCR) (currentSecurity_regs s)
  unfold reportAt2
  simp only [Bind.bind]
  repeat' first
    | with_reducible refine bind_preserves _ _ _ ?_ ?_
    | with_reducible refine ite_preserves _ _ _ _ ?_ ?_
    | with_reducible exact ec_edscr _ _
    | with_reducible exact isSecureEL2_edscr
    | with_reducible exact hSec
    | with_reducible exact pfarSet_edscr _ _
    | with_reducible exact assert_edscr _ _
    | solve | intro s; with_reducible rfl
    | intro value
  all_goals rfl

private theorem report3_edscr (e : ExceptionRecord) : Preserves edscrP (reportAt3 e) := by
  have hSec : Preserves edscrP (CurrentSecurityState ()) :=
    fun s => congrArg (fun r : Regs => r.bank_BitVec_32 ._EDSCR) (currentSecurity_regs s)
  unfold reportAt3
  simp only [Bind.bind]
  repeat' first
    | with_reducible refine bind_preserves _ _ _ ?_ ?_
    | with_reducible refine ite_preserves _ _ _ _ ?_ ?_
    | with_reducible exact ec_edscr _ _
    | with_reducible exact isSecureEL2_edscr
    | with_reducible exact hSec
    | with_reducible exact pfarSet_edscr _ _
    | with_reducible exact assert_edscr _ _
    | solve | intro s; with_reducible rfl
    | intro value
  all_goals rfl

private theorem number_edscr : Preserves edscrP (GetBRBENumRecords ()) := by
  simp only [GetBRBENumRecords, Bind.bind]
  repeat' first
    | with_reducible refine bind_preserves _ _ _ ?_ ?_
    | with_reducible refine ite_preserves _ _ _ _ ?_ ?_
    | with_reducible exact assert_edscr _ _
    | with_reducible exact pure_preserves _ _
    | solve | intro b; with_reducible rfl
    | intro b
  all_goals rfl

private theorem branchBuffer_edscr (ccu : BitVec 1) (cc : BitVec 14) (lastfailed transactional :
  BitVec 1)
    (kind : BitVec 6) (el : BitVec 2) (mispredict : BitVec 1) (valid : BitVec 2) (source target :
      BitVec 64) :
    Preserves edscrP (UpdateBranchRecordBuffer ccu cc lastfailed transactional kind el mispredict
      valid source target) := by
  simp only [UpdateBranchRecordBuffer, Bind.bind, ForIn.forIn, ForIn'.forIn', IntRange.forIn']
  repeat' first
    | with_reducible exact number_edscr
    | with_reducible refine bind_preserves _ _ _ ?_ ?_
    | with_reducible refine ite_preserves _ _ _ _ ?_ ?_
    | with_reducible refine
        IsaWitness.Std.Kit.Core.SourceLoopFrames.int_range_loop_preserves _ _ _ ?_ _ _ _
    | with_reducible exact pure_preserves _ _
    | with_reducible exact assert_edscr _ _
    | solve | intro b; with_reducible rfl
    | intro b
  all_goals rfl

private theorem branchCycleWhile_edscr (start : BitVec 6 × Int) :
    Preserves edscrP
      (sailWhileFuelM (fuel := 1048576) (fun (_, cc) => pure (cc ≥b (2 ^i 9))) start
        (fun (exponent, cc) => pure (BitVec.addInt exponent 1, fdiv_int cc 2)) : SailM (BitVec 6 ×
          Int)) :=
  IsaWitness.Std.Kit.Core.SourceLoopFrames.while_preserves _ _ _ _ _ (fun _ _ => rfl) (fun _ _ =>
    rfl)

private theorem branchCycle_edscr : Preserves edscrP (BranchEncCycleCount ()) := by
  simp only [BranchEncCycleCount, BRBCycleCountingEnabled, FirstBranchAfterProhibited,
    BranchRawCycleCount, Bind.bind]
  repeat' first
    | with_reducible refine bind_preserves _ _ _ ?_ ?_
    | with_reducible refine ite_preserves _ _ _ _ ?_ ?_
    | with_reducible exact branchCycleWhile_edscr _
    | solve | intro s; with_reducible rfl
    | split
    | intro value
  all_goals first | rw [IsaWitness.Std.Regime.haveEL_run]; rfl | rfl

private theorem pmuCounter_edscr (event : BitVec 16) (increment index : Int) :
    Preserves edscrP (PMUEvent__2 event increment index) := by
  simp only [PMUEvent__2, UsingAArch32, Bind.bind]
  repeat' first
    | with_reducible refine bind_preserves _ _ _ ?_ ?_
    | with_reducible refine ite_preserves _ _ _ _ ?_ ?_
    | with_reducible exact assert_edscr _ _
    | solve | intro s; with_reducible rfl
    | intro value
  all_goals first | rw [IsaWitness.Std.Regime.haveAArch64_run]; rfl | rfl

private theorem pmuBrbEvent_edscr : Preserves edscrP (PMUEvent PMU_EVENT_BRB_FILTRATE) := by
  unfold PMUEvent PMUEvent__1
  have hspe : SPEEvent PMU_EVENT_BRB_FILTRATE = pure () := rfl
  simp only [hspe, show (PMU_EVENT_BRB_FILTRATE == PMU_EVENT_INST_RETIRED) = false from rfl,
    Bool.and_false]
  simp only [bind_assoc, ite_bind_eq, pure_bind, Bool.false_eq_true, ite_false]
  simp only [Bind.bind, ForIn.forIn, ForIn'.forIn', IntRange.forIn']
  repeat' first
    | with_reducible refine bind_preserves _ _ _ ?_ ?_
    | with_reducible refine ite_preserves _ _ _ _ ?_ ?_
    | with_reducible refine
        IsaWitness.Std.Kit.Core.SourceLoopFrames.int_range_loop_preserves _ _ _ ?_ _ _ _
    | with_reducible exact pmuCounter_edscr _ _ _
    | intro value
  all_goals first | rw [IsaWitness.Std.Regime.haveAArch64_run]; rfl | rfl

private theorem brbeLift_edscr {α : Type} (act : SailM α) (h : Preserves edscrP act) :
    Preserves edscrP (liftM act : SailME Unit α) := except_lift_preserves _ _ h

private theorem brbeEntry_edscr (rec : ExceptionRecord) (ret address : BitVec 64)
    (el : BitVec 2) (trapped : Bool) :
    Preserves edscrP (BRBEException rec ret address el trapped) := by
  unfold BRBEException
  refine IsaWitness.Std.Kit.Core.SourceLoopFrames.early_return_run_preserves _ _ ?_
  simp only [Bind.bind]
  repeat' first
    | with_reducible refine except_bind_preserves _ _ _ ?_ ?_
    | with_reducible refine bind_preserves _ _ _ ?_ ?_
    | with_reducible refine ite_preserves _ _ _ _ ?_ ?_
    | solve
      | with_reducible apply brbeLift_edscr
        first
          | exact fun s =>
              congrArg (fun r : Regs => r.bank_BitVec_32 ._EDSCR) (branchRecordAllowed_regs _ s)
          | exact branchCycle_edscr
          | exact branchBuffer_edscr _ _ _ _ _ _ _ _ _ _
          | exact fun s =>
              congrArg (fun r : Regs => r.bank_BitVec_32 ._EDSCR)
                (congrArg Prod.fst (branchAddr_rmte _ _ s))
          | exact pmuBrbEvent_edscr
          | exact fun _ => rfl
    | intro value
  all_goals try rfl
  all_goals
    generalize rec.exceptype = kind
    cases kind <;> try rfl
    dsimp only
    let syn := BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb rec.syndrome 23 20)
    by_cases h0 : (syn == 0#4) = true
    · simp only [show (BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb rec.syndrome 23 20) == 0#4)
      = true
        from h0, ite_true]
      rfl
    · by_cases h1 : (syn == 1#4) = true
      · simp only [show ¬(BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb rec.syndrome 23 20) ==
        0#4) = true
          from h0, show (BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb rec.syndrome 23 20) ==
            1#4) = true
          from h1, ite_true]
        rfl
      · by_cases h2 : (syn == 2#4) = true <;>
          simp only [syn] at h0 h1 h2 <;>
          simp only [h0, h1, h2, ite_true] <;> rfl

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

private noncomputable def reportAndRecord (el : BitVec 2) (e : ExceptionRecord)
    (ret : BitVec 64) (vo : Int) (report : SailM Unit) : SailM Unit := do
  if !(e.exceptype == .Exception_IRQ || e.exceptype == .Exception_FIQ) then report else pure ()
  let hasBrb ← HaveBRBExt ()
  if hasBrb then
    let base ← VBAR_read el
    BRBEException e ret (Sail.BitVec.extractLsb base 63 11 +++ integer_subrange vo 10 0)
      el e.trappedsyscallinst
  else pure ()
  pure ()

private theorem seg4pre_edscr (el : BitVec 2) (hel : el ≠ 0#2) (e : ExceptionRecord)
    (ret : BitVec 64) (vo : Int) : Preserves edscrP (seg4pre el e ret vo) := by
  have hstep : ∀ (report : SailM Unit), Preserves edscrP report →
      Preserves edscrP (reportAndRecord el e ret vo report) := by
    intro report hr
    have hv : Preserves edscrP (VBAR_read el) :=
      fun s => congrArg (fun r : Regs => r.bank_BitVec_32 ._EDSCR) (vbar_regs el s)
    have hfeat : Preserves edscrP (HaveBRBExt ()) := fun _ => rfl
    have hbr (address : BitVec 64) :
        Preserves edscrP (BRBEException e ret address el e.trappedsyscallinst) :=
      brbeEntry_edscr e ret address el _
    simp only [reportAndRecord, Bind.bind]
    repeat' first
      | with_reducible refine bind_preserves _ _ _ ?_ ?_
      | with_reducible refine ite_preserves _ _ _ _ ?_ ?_
      | with_reducible exact hr
      | with_reducible exact hv
      | with_reducible exact hfeat
      | with_reducible exact hbr _
      | solve | intro s; with_reducible rfl
      | intro value
    all_goals first | exact hbr _ _ | rfl
  rcases el_cases el hel with rfl | rfl | rfl
  · rw [seg4pre_at1]; exact hstep _ (report1_edscr e)
  · rw [seg4pre_at2]; exact hstep _ (report2_edscr e)
  · rw [seg4pre_at3]; exact hstep _ (report3_edscr e)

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
    ite_false, ite_true,
    bind_assoc, pure_bind]
  have hBA (va : BitVec 64) (el : BitVec 2) : Preserves edscrP (AArch64_BranchAddr va el) :=
    fun s => congrArg (fun r : Regs => r.bank_BitVec_32 ._EDSCR) (congrArg Prod.fst (branchAddr_rmte
      va el s))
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
      | with_reducible exact fun s => by simp [isFeatureImplemented_run]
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
      (fun s => congrArg (fun r : Regs => r.bank_BitVec_32 ._EDSCR) (congrArg Prod.fst (nmi_rmte el
        s))) fun b =>
    bind_preserves edscrP _ _ (hp_p5N b) fun _ =>
    bind_preserves edscrP _ _ hp_p5M fun _ =>
    bind_preserves edscrP _ _
      (fun s => congrArg (fun r : Regs => r.bank_BitVec_32 ._EDSCR) (congrArg Prod.fst (pan_rmte
        s))) fun c =>
    bind_preserves edscrP _ _ (hp_p5P c) fun _ =>
    bind_preserves edscrP _ _ hp_tail fun _ => hp_vec

/-- **Unconditional `_EDSCR` preservation across `AArch64_TakeException`.**
Holds for every target level `el ≠ 0#2`, every exception record, and all `FEAT_BRBE`/`FEAT_SPE`
configurations under `Iesb.EntryCtx el s` and `CatchQuiet s`. -/
theorem takeException_preserves_edscr
    (el : BitVec 2) (hel : el ≠ 0#2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int)
    (s t : State) (hc : Iesb.EntryCtx el s) (hq : CatchQuiet s)
    (hrun : AArch64_TakeException el rec ret off s = .error (.User (.Error_ExceptionTaken ())) t) :
    Register._EDSCR.get t.regs = Register._EDSCR.get s.regs := by
  obtain ⟨s2, u, w, hr, hm, hs, same⟩ :=
    Iesb.takeException_segment el rec ret off s t hc hq (.Error_ExceptionTaken ()) hrun
  have path : EntrySeg2 el rec ret off s (.Error_ExceptionTaken ()) w := ⟨s2, u, hr, hm, hs⟩
  obtain ⟨s2', u', vo, u3, spsr, u3', rec', u4, u5, u6, hs2', hu', hu3, hu3', -, h4, h5, h6, hw6, -,
    -⟩ :=
    takeException_cuts_of_segment el rec ret off s hc hq (.Error_ExceptionTaken ()) w path
  have h1 : edscrP u' = edscrP s2' :=
    edscr_of_restore (by decide) (mz_sve el) hu'
  have h2 : edscrP u3 = edscrP u' := by
    have hr := voBlock_regs el off u'; rw [hu3] at hr; exact congrArg (fun r : Regs =>
      r.bank_BitVec_32 ._EDSCR) hr
  have h3 : edscrP u3' = edscrP u3 := by
    have hr := spsrBlock_regs el rec u3; rw [hu3'] at hr; exact congrArg (fun r : Regs =>
      r.bank_BitVec_32 ._EDSCR) hr
  have h4' : edscrP u4 = edscrP u3' := by
    have hp := seg4pre_edscr el hel rec' ret vo u3'; rw [h4] at hp; exact hp
  have hnot_save : Loc.bBitVec_32 ._EDSCR ∉ saveFootprint el := by
    rcases el_cases el hel with rfl | rfl | rfl <;> decide
  have h5' : edscrP u5 = edscrP u4 :=
    edscr_of_restore hnot_save (head5_save el hel rec' ret off false vo spsr) h5
  have h6' : edscrP u6 = edscrP u5 := by
    have hp := post5_edscr el rec' ret off vo spsr u5; rw [h6] at hp; exact hp
  have htregs : t.regs = u6.regs := (congrArg Prod.fst same).trans hw6
  change edscrP t = edscrP s
  rw [show edscrP t = edscrP u6 by simp only [edscrP, htregs], h6', h5', h4', h3, h2, h1,
      show edscrP s2' = edscrP s by simp only [edscrP, hs2']]

/-- Corollary: `AArch64_TakeException` unconditionally preserves the signed S3 `_EDSCR` status
condition `(Register._EDSCR.get _.regs).extractLsb' 0 6 ∈ [1#6, 2#6]`. -/
theorem takeException_preserves_edscrOk
    (el : BitVec 2) (hel : el ≠ 0#2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int)
    (s t : State) (hc : Iesb.EntryCtx el s) (hq : CatchQuiet s)
    (hOk : (Register._EDSCR.get s.regs).extractLsb' 0 6 ∈ ([1#6, 2#6] : List (BitVec 6)))
    (hrun : AArch64_TakeException el rec ret off s = .error (.User (.Error_ExceptionTaken ())) t) :
    (Register._EDSCR.get t.regs).extractLsb' 0 6 ∈ ([1#6, 2#6] : List (BitVec 6)) := by
  rw [takeException_preserves_edscr el hel rec ret off s t hc hq hrun]
  exact hOk


end IsaWitness.ModelIface.Arch.S3Interrupt
end
