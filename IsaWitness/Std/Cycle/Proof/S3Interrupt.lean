/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Defs
public import IsaWitness.Std.Cycle.Outcome
public import IsaWitness.Std.UserView.Entry.Internal.CycleInterruptNoME
public import IsaWitness.Std.Cycle.Proof.PilotC3
import all IsaWitness.Std.Cycle.Proof.PilotC3
import all IsaWitness.Std.Cycle.Proof.PilotAddImm
import all IsaWitness.Std.UserView.Entry.Internal.CycleInterruptNoME
import all IsaWitness.Std.Arch.Exception.Internal.Entry
import all IsaWitness.Std.Arch.Exception.Internal.EntryInterruptRoutes
import all IsaWitness.Std.Arch.Exception.Internal.EntryCuts
import all IsaWitness.Std.Arch.Exception.Internal.EntrySaveFrame
import all IsaWitness.Std.Arch.Exception.Internal.EntrySveFrame
import all IsaWitness.Std.Arch.Exception.Internal.EntryVectorOffsetFrame
import all IsaWitness.Std.Arch.Exception.Internal.EntrySpsrFrame
import all IsaWitness.Std.Arch.Exception.Internal.EntryBranchReads
import all IsaWitness.Std.Arch.Exception.Internal.EntryProfileReads
import all IsaWitness.Std.Arch.Exception.Internal.PcFrames
import all IsaWitness.Std.Arch.Exception.Internal.A64Tail
import all IsaWitness.Std.Arch.Exception.Internal.RdFrames
import all IsaWitness.Std.Arch.Exception.Internal.Post5Split
import all IsaWitness.Std.Arch.Exception.Internal.Post5Reads
import IsaWitness.Std.Arch.Exception.Internal.ReportAt
import all IsaWitness.Std.Arch.Exception.Internal.EntryPostPstate
import all IsaWitness.Std.Arch.Exception.Internal.EntryIesbObserved
import all IsaWitness.Std.Kit.Core.SourceLoopFrames
import all IsaWitness.Std.Model.Regime

/-!
# S3 Interrupt Phase (`PartInterrupt`) & Unconditional `_EDSCR` Preservation

Proves two reusable L1 theorems for signed S3:
1. `takeException_preserves_edscr` / `takeException_preserves_edscrOk`: `AArch64_TakeException`
   unconditionally preserves `Register._EDSCR.get s.regs` (for all `el ≠ 0#2`, all `rec`, all
   `FEAT_BRBE` / `FEAT_SPE` configurations) under `Iesb.EntryCtx el s` and `CatchQuiet s`.
   Covers `_EDSCR` status preservation for every exception path in S3 (interrupts, fetch faults,
   synchronous taken exceptions, and undefined faults).
2. `takePendingInterrupts_part_outcome`: complete 6-arm outcome for `TakePendingInterrupts`
   (quiet with `Drive.Same`, or interrupt taken with `Iesb.Receipt`, target EL, `ExceptionClass`,
   pre-entry state relation, and preserved `_EDSCR` status).
3. `s3_interrupt_sat`: live witness proving all hypotheses are jointly satisfiable.
-/

public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Exception.Iesb
open IsaWitness.Std.Kit.Core.ObservationFrame
open IsaWitness.Std.UserView.LocAlg
open IsaWitness.Std.Regime

namespace IsaWitness.Std.Cycle.Proof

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

private theorem pfarSet_edscr (el : BitVec 2) (v : BitVec 64) : Preserves edscrP (PFAR_set el v) := by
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

private theorem branchBuffer_edscr (ccu : BitVec 1) (cc : BitVec 14) (lastfailed transactional : BitVec 1)
    (kind : BitVec 6) (el : BitVec 2) (mispredict : BitVec 1) (valid : BitVec 2) (source target : BitVec 64) :
    Preserves edscrP (UpdateBranchRecordBuffer ccu cc lastfailed transactional kind el mispredict valid source target) := by
  simp only [UpdateBranchRecordBuffer, Bind.bind, ForIn.forIn, ForIn'.forIn', IntRange.forIn']
  repeat' first
    | with_reducible exact number_edscr
    | with_reducible refine bind_preserves _ _ _ ?_ ?_
    | with_reducible refine ite_preserves _ _ _ _ ?_ ?_
    | with_reducible refine IsaWitness.Std.Kit.Core.SourceLoopFrames.int_range_loop_preserves _ _ _ ?_ _ _ _
    | with_reducible exact pure_preserves _ _
    | with_reducible exact assert_edscr _ _
    | solve | intro b; with_reducible rfl
    | intro b
  all_goals rfl

private theorem branchCycleWhile_edscr (start : BitVec 6 × Int) :
    Preserves edscrP
      (sailWhileFuelM (fuel := 1048576) (fun (_, cc) => pure (cc ≥b (2 ^i 9))) start
        (fun (exponent, cc) => pure (BitVec.addInt exponent 1, fdiv_int cc 2)) : SailM (BitVec 6 × Int)) :=
  IsaWitness.Std.Kit.Core.SourceLoopFrames.while_preserves _ _ _ _ _ (fun _ _ => rfl) (fun _ _ => rfl)

private theorem branchCycle_edscr : Preserves edscrP (BranchEncCycleCount ()) := by
  simp only [BranchEncCycleCount, BRBCycleCountingEnabled, FirstBranchAfterProhibited, BranchRawCycleCount, Bind.bind]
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
  simp only [hspe, show (PMU_EVENT_BRB_FILTRATE == PMU_EVENT_INST_RETIRED) = false from rfl, Bool.and_false]
  simp only [bind_assoc, ite_bind_eq, pure_bind, Bool.false_eq_true, ite_false]
  simp only [Bind.bind, ForIn.forIn, ForIn'.forIn', IntRange.forIn']
  repeat' first
    | with_reducible refine bind_preserves _ _ _ ?_ ?_
    | with_reducible refine ite_preserves _ _ _ _ ?_ ?_
    | with_reducible refine IsaWitness.Std.Kit.Core.SourceLoopFrames.int_range_loop_preserves _ _ _ ?_ _ _ _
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
          | exact fun s => congrArg (fun r : Regs => r.bank_BitVec_32 ._EDSCR) (branchRecordAllowed_regs _ s)
          | exact branchCycle_edscr
          | exact branchBuffer_edscr _ _ _ _ _ _ _ _ _ _
          | exact fun s => congrArg (fun r : Regs => r.bank_BitVec_32 ._EDSCR) (congrArg Prod.fst (branchAddr_rmte _ _ s))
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
    · simp only [show (BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb rec.syndrome 23 20) == 0#4) = true
        from h0, ite_true]
      rfl
    · by_cases h1 : (syn == 1#4) = true
      · simp only [show ¬(BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb rec.syndrome 23 20) == 0#4) = true
          from h0, show (BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb rec.syndrome 23 20) == 1#4) = true
          from h1, ite_true]
        rfl
      · by_cases h2 : (syn == 2#4) = true <;>
          simp only [syn] at h0 h1 h2 <;>
          simp only [h0, h1, h2, ite_true] <;> rfl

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
  simp only [BranchTo, Sail.BitVec.length, l32, l64, hb, Bool.and_false, Bool.false_eq_true, ite_false, ite_true,
    bind_assoc, pure_bind]
  have hBA (va : BitVec 64) (el : BitVec 2) : Preserves edscrP (AArch64_BranchAddr va el) :=
    fun s => congrArg (fun r : Regs => r.bank_BitVec_32 ._EDSCR) (congrArg Prod.fst (branchAddr_rmte va el s))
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
      (fun s => congrArg (fun r : Regs => r.bank_BitVec_32 ._EDSCR) (congrArg Prod.fst (nmi_rmte el s))) fun b =>
    bind_preserves edscrP _ _ (hp_p5N b) fun _ =>
    bind_preserves edscrP _ _ hp_p5M fun _ =>
    bind_preserves edscrP _ _
      (fun s => congrArg (fun r : Regs => r.bank_BitVec_32 ._EDSCR) (congrArg Prod.fst (pan_rmte s))) fun c =>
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
  obtain ⟨s2', u', vo, u3, spsr, u3', rec', u4, u5, u6, hs2', hu', hu3, hu3', -, h4, h5, h6, hw6, -, -⟩ :=
    takeException_cuts_of_segment el rec ret off s hc hq (.Error_ExceptionTaken ()) w path
  have h1 : edscrP u' = edscrP s2' :=
    edscr_of_restore (by decide) (mz_sve el) hu'
  have h2 : edscrP u3 = edscrP u' := by
    have hr := voBlock_regs el off u'; rw [hu3] at hr; exact congrArg (fun r : Regs => r.bank_BitVec_32 ._EDSCR) hr
  have h3 : edscrP u3' = edscrP u3 := by
    have hr := spsrBlock_regs el rec u3; rw [hu3'] at hr; exact congrArg (fun r : Regs => r.bank_BitVec_32 ._EDSCR) hr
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

/-! ## Part 2: Complete 6-arm `TakePendingInterrupts` outcome (`PartInterrupt`) -/

private theorem selectedInterrupt_receipt
    (s before entry : State) (req : InterruptReq) (kind : Exception) (virtual : Bool)
    (el : BitVec 2) (rec : ExceptionRecord) (off : Int)
    (supported : kind = .Exception_IRQ ∨ kind = .Exception_FIQ ∨ kind = .Exception_SError)
    (hCfg : EntryLivenessConfig before.regs) (hEl0 : before.regs.PSTATE.EL = EL0)
    (hSameB : Drive.Same s before)
    (hChosen : TakePendingInterrupts req s =
      (ordinaryInterruptCaller kind virtual req.iesb_req >>= fun _ => pure true) before)
    (hRoute : ∀ next : BitVec 2 → ExceptionRecord → BitVec 64 → Int → SailM Unit,
      ordinaryInterruptRoute kind virtual req.iesb_req next before = next el rec before.regs._PC off entry)
    (hCtx : Iesb.EntryCtx el entry) (hQuiet : CatchQuiet entry)
    (hEdscr : (Register._EDSCR.get entry.regs).extractLsb' 0 6 ∈ ([1#6, 2#6] : List (BitVec 6))) :
    ∃ t,
      TakePendingInterrupts req s = .error (.User (.Error_ExceptionTaken ())) t ∧
      rec.exceptype = kind ∧
      t.regs.PSTATE.EL = el ∧
      Iesb.Receipt Iesb.entrySub el rec s.regs._PC off entry t ∧
      (Register._EDSCR.get t.regs).extractLsb' 0 6 ∈ ([1#6, 2#6] : List (BitVec 6)) := by
  obtain ⟨hEl, hf, sve, sme, hKind, hPA⟩ :=
    ordinaryInterrupt_route_facts kind virtual req.iesb_req supported before entry el rec
      before.regs._PC off hRoute
  have hk : EntryLivenessKind rec.exceptype := by
    rw [hKind, entryLivenessKind_iff]
    rcases supported with rfl | rfl | rfl <;> simp
  have hLength : EntryReportReadsLength rec.exceptype → entry.regs.«__ThisInstrEnc» ≠ .__T16 := by
    rw [hKind, entryReportReadsLength_iff]
    rcases supported with rfl | rfl | rfl <;> simp
  obtain ⟨t, hTaken⟩ := takeException_el0_taken el rec before.regs._PC off entry hCtx hQuiet
    (hEl.trans hEl0) (EntryLivenessConfig.congr hf sve sme hCfg) (EntryLivenessRecord.intro hk hLength hPA)
  have hObs := (Iesb.takeException_observed el rec before.regs._PC off entry hCtx hQuiet).2
    (.Error_ExceptionTaken ()) t hTaken
  have hPcB : before.regs._PC = s.regs._PC := congrArg Regs._PC hSameB.1
  have hRec : Iesb.Receipt Iesb.entrySub el rec s.regs._PC off entry t := by
    have hr := hObs.2; rwa [hPcB] at hr
  have hElT : t.regs.PSTATE.EL = el := by
    obtain ⟨q, d, _, _, _, hps, _, _, _, _, _⟩ := hRec
    simp only [hps, entryPState, apply_ite ProcState.EL, ite_self]
  have hEdscrT := takeException_preserves_edscrOk el hCtx.el_ne0 rec before.regs._PC off entry t
    hCtx hQuiet hEdscr hTaken
  have hOrd : ordinaryInterruptCaller kind virtual req.iesb_req before =
      AArch64_TakeException el rec before.regs._PC off entry := by
    rw [← ordinaryInterruptRoute_agrees kind virtual req.iesb_req supported]
    exact hRoute AArch64_TakeException
  exact ⟨t, by simp only [hChosen, bind, EStateM.bind, hOrd, hTaken], hKind, hElT, hRec, hEdscrT⟩

/-- Complete 6-arm `TakePendingInterrupts` outcome for signed S3 `PartInterrupt`:
either returns `.ok false t` with `Drive.Same s t`, or takes an architectural interrupt
(`.irq`, `.fiq`, or `.serror`) with an S6 `Iesb.Receipt`, target EL, `ExceptionClass`,
pre-entry state relation (`Drive.Same s entry` for IRQ/FIQ, or `HCR_EL2.VSE := 0` for virtual
SError), and preserved `_EDSCR` status. -/
theorem takePendingInterrupts_part_outcome (s : State) (req : InterruptReq)
    (hExec : CycleExecReady s)
    (hInt : CycleInterruptEntryConfig s.regs)
    (hEdscr : (Register._EDSCR.get s.regs).extractLsb' 0 6 ∈ ([1#6, 2#6] : List (BitVec 6))) :
    (∃ t, TakePendingInterrupts req s = .ok false t ∧ Drive.Same s t) ∨
    (∃ (t entry : State) (el : BitVec 2) (rec : ExceptionRecord) (off : Int) (cls : ExceptionClass),
      TakePendingInterrupts req s = .error (.User (.Error_ExceptionTaken ())) t ∧
      (cls = .irq ∨ cls = .fiq ∨ cls = .serror) ∧
      cls = ExceptionClass.ofException rec.exceptype ∧
      (el = 1#2 ∨ el = 2#2 ∨ el = 3#2) ∧
      t.regs.PSTATE.EL = el ∧
      Iesb.Receipt Iesb.entrySub el rec s.regs._PC off entry t ∧
      (Drive.Same s entry ∨
        (cls = .serror ∧
          entry.regs = Register.HCR_EL2.set (Sail.BitVec.updateSubrange (Register.HCR_EL2.get s.regs) 8 8 0#1) s.regs)) ∧
      (Register._EDSCR.get t.regs).extractLsb' 0 6 ∈ ([1#6, 2#6] : List (BitVec 6))) := by
  obtain ⟨step, _⟩ := (cycleExecReady_iff s).1 hExec
  obtain ⟨entryConfig, noNmi, noTme, ras⟩ := hInt
  obtain ⟨action, before, arm, same, result⟩ :=
    guardedInterruptHook s req step.user noNmi noTme
  have noRme : featureAt s.regs .FEAT_RME = false := entryConfig.2.2.2.2.1
  have user := userCtx_congr step.user same.1
  have halted : haltedAt before.regs = false := same.1 ▸ haltedAt_of_off step.off
  have ns : featureAt before.regs .FEAT_RME = false := same.1 ▸ noRme
  have tme : featureAt before.regs .FEAT_TME = false := same.1 ▸ noTme
  have beforeCfg : EntryLivenessConfig before.regs := same.1 ▸ entryConfig
  have beforeQuiet := Decode.catchQuiet_of_off s before step.off same
  have guard {route : BitVec 64 → BitVec 1} (h : VirtualGuard s route) : VirtualGuard before route := by
    unfold VirtualGuard at *
    have e2 := el2Enabled_congr s before same.1 step.user.noAArch32Above.2.2
    exact ⟨e2.trans h.1, by simpa only [same.1] using h.2.1, by simpa only [same.1] using h.2.2⟩
  have plainCtx {entry : State} {el : BitVec 2} (frame : Drive.Same before entry)
      (target : InterruptTarget entry el) : Iesb.EntryCtx el entry := by
    rcases target with ⟨higher, available, enabled⟩
    exact Decode.exceptionEntry_ctx_of_available entry entry (same_refl' entry)
      (userCtx_congr user frame.1) (frame.1 ▸ halted) (frame.1 ▸ ns) (frame.1 ▸ tme)
      el higher available enabled
  have plainQuiet {entry : State} (frame : Drive.Same before entry) : CatchQuiet entry := by
    unfold CatchQuiet at *; simpa only [frame.1] using beforeQuiet
  have firstLevel (entry : State) : InterruptTarget entry EL1 :=
    ⟨by decide, rfl, fun equal => by cases equal⟩
  cases arm with
  | quiet =>
    exact Or.inl ⟨before, by rw [result]; rfl, same⟩
  | physicalIrq =>
    obtain ⟨entry, el, rec, frame, target, route⟩ := physicalIRQCut before user.el0 user.noAArch32Above.2.2
    have hSameE : Drive.Same s entry := same_trans' same frame
    have hCtx := plainCtx frame target
    obtain ⟨t, hTaken, hKind, hElT, hRec, hEdscrT⟩ :=
      selectedInterrupt_receipt s before entry req .Exception_IRQ false el rec 0x80 (.inl rfl)
        beforeCfg user.el0 same result route hCtx (plainQuiet frame) (by rw [hSameE.1]; exact hEdscr)
    exact Or.inr ⟨t, entry, el, rec, 0x80, .irq, hTaken, .inl rfl, by rw [hKind]; rfl,
      el_cases el target.1, hElT, hRec, .inl hSameE, hEdscrT⟩
  | physicalFiq =>
    obtain ⟨entry, el, rec, frame, target, route⟩ := physicalFIQCut before user.el0 user.noAArch32Above.2.2
    have hSameE : Drive.Same s entry := same_trans' same frame
    have hCtx := plainCtx frame target
    obtain ⟨t, hTaken, hKind, hElT, hRec, hEdscrT⟩ :=
      selectedInterrupt_receipt s before entry req .Exception_FIQ false el rec 0x100 (.inr (.inl rfl))
        beforeCfg user.el0 same result route hCtx (plainQuiet frame) (by rw [hSameE.1]; exact hEdscr)
    exact Or.inr ⟨t, entry, el, rec, 0x100, .fiq, hTaken, .inr (.inl rfl), by rw [hKind]; rfl,
      el_cases el target.1, hElT, hRec, .inl hSameE, hEdscrT⟩
  | virtualIrq enabled =>
    obtain ⟨e2, tge, routed⟩ := guard enabled
    obtain ⟨entry, rec, frame, route⟩ := virtualIRQCut before user.el0 e2 tge routed
    have hSameE : Drive.Same s entry := same_trans' same frame
    have hCtx := plainCtx frame (firstLevel entry)
    obtain ⟨t, hTaken, hKind, hElT, hRec, hEdscrT⟩ :=
      selectedInterrupt_receipt s before entry req .Exception_IRQ true EL1 rec 0x80 (.inl rfl)
        beforeCfg user.el0 same result route hCtx (plainQuiet frame) (by rw [hSameE.1]; exact hEdscr)
    exact Or.inr ⟨t, entry, EL1, rec, 0x80, .irq, hTaken, .inl rfl, by rw [hKind]; rfl,
      .inl rfl, hElT, hRec, .inl hSameE, hEdscrT⟩
  | virtualFiq enabled =>
    obtain ⟨e2, tge, routed⟩ := guard enabled
    obtain ⟨entry, rec, frame, route⟩ := virtualFIQCut before user.el0 e2 tge routed
    have hSameE : Drive.Same s entry := same_trans' same frame
    have hCtx := plainCtx frame (firstLevel entry)
    obtain ⟨t, hTaken, hKind, hElT, hRec, hEdscrT⟩ :=
      selectedInterrupt_receipt s before entry req .Exception_FIQ true EL1 rec 0x100 (.inr (.inl rfl))
        beforeCfg user.el0 same result route hCtx (plainQuiet frame) (by rw [hSameE.1]; exact hEdscr)
    exact Or.inr ⟨t, entry, EL1, rec, 0x100, .fiq, hTaken, .inr (.inl rfl), by rw [hKind]; rfl,
      .inl rfl, hElT, hRec, .inl hSameE, hEdscrT⟩
  | virtualSError enabled =>
    obtain ⟨e2, tge, routed⟩ := guard enabled
    obtain ⟨entry, rec, regs, route⟩ :=
      virtualSErrorCut before user.el0 user.noAArch32Above (same.1 ▸ ras) e2 tge routed
    have hRegsS : entry.regs =
        Register.HCR_EL2.set (Sail.BitVec.updateSubrange (Register.HCR_EL2.get s.regs) 8 8 0#1) s.regs := by
      rw [regs]; unfold afterVirtualSError; rw [same.1]
    have entryUser : Debug.UserCtx entry := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [regs]
      · exact user.el0
      · exact user.aarch64
      · exact user.noAArch32Above
      · exact user.securityEncoding
      · exact user.aa64el0
      · exact user.pmuCounters
    have entryQuiet : CatchQuiet entry := by
      unfold CatchQuiet at *; rw [regs]; exact beforeQuiet
    have hCtx := Decode.exceptionEntry_ctx_of_halted entry entry (same_refl' entry) entryUser
      (by rw [regs]; exact halted) (by rw [regs]; exact ns) (by rw [regs]; exact tme)
      EL1 (.inl rfl) (fun equal => by cases equal)
    have hEdscrE : (Register._EDSCR.get entry.regs).extractLsb' 0 6 ∈ ([1#6, 2#6] : List (BitVec 6)) := by
      rw [hRegsS]; exact hEdscr
    obtain ⟨t, hTaken, hKind, hElT, hRec, hEdscrT⟩ :=
      selectedInterrupt_receipt s before entry req .Exception_SError true EL1 rec 0x180 (.inr (.inr rfl))
        beforeCfg user.el0 same result route hCtx entryQuiet hEdscrE
    exact Or.inr ⟨t, entry, EL1, rec, 0x180, .serror, hTaken, .inr (.inr rfl), by rw [hKind]; rfl,
      .inl rfl, hElT, hRec, .inr ⟨rfl, hRegsS⟩, hEdscrT⟩

/-! ## Part 3: Live witness (`s3_interrupt_sat`) -/

/-- Witness that all hypotheses of `takePendingInterrupts_part_outcome` are jointly satisfiable. -/
theorem s3_interrupt_sat :
    ∃ (s : State) (_req : InterruptReq),
      CycleExecReady s ∧
      CycleInterruptEntryConfig s.regs ∧
      (Register._EDSCR.get s.regs).extractLsb' 0 6 ∈ ([1#6, 2#6] : List (BitVec 6)) := by
  refine ⟨witStateIrq, default, ?_, witRegsIrq_intCfg, by unfold witStateIrq witRegsIrq; decide⟩
  refine ⟨userReadyCycle_to_stepReady witStateIrq_userReadyCycle (fun h => by cases h), ?_⟩
  exact ⟨witRegsIrq_intCfg.1.2.2.2.2.1,
    by unfold witStateIrq witRegsIrq; decide,
    by unfold witStateIrq witRegsIrq; decide⟩


end IsaWitness.Std.Cycle.Proof
end
