/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryIesbSuffix
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryCuts
public import IsaWitness.ModelIface.Arch.Exception.Internal.Post5Split
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryIesbObserved
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryProfileReads
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SourceLoopFrames

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.Exception IsaWitness.Std.Exception.Iesb
open IsaWitness.Std.Kit.Core.ObservationFrame

namespace IsaWitness.Std.Exception.TakeExceptionEdscr
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

def edscrP (s : State) : BitVec 32 := Register._EDSCR.get s.regs


theorem assert_edscr (c : Bool) (msg : String) : Preserves edscrP (assert c msg) := by
  intro s; cases c <;> rfl

theorem edscr_of_restore {fp : Footprint} {act : SailM Unit}
    (hnot : Loc.bBitVec_32 ._EDSCR ∉ fp)
    (hf : Preserves (fun s => fp.restore default s.regs) act)
    {s t : State} (hr : act s = .ok () t) : edscrP t = edscrP s := by
  have h := hf s
  rw [hr] at h
  simp only [stateOf] at h
  have hsave : ∀ (L : Footprint) (a b : Regs), Loc.bBitVec_32 ._EDSCR ∉ L →
      Register._EDSCR.get (L.restore a b) = Register._EDSCR.get b := by
    intro L
    induction L with
    | nil => intro a b _; rfl
    | cons l rest ih =>
      intro a b hmem
      have hne : l ≠ Loc.bBitVec_32 ._EDSCR := fun e => hmem (e ▸ List.mem_cons_self ..)
      have hrest : Loc.bBitVec_32 ._EDSCR ∉ rest := fun hm => hmem (List.mem_cons_of_mem _ hm)
      change Register._EDSCR.get (Footprint.restore rest a (l.copy a b)) = Register._EDSCR.get b
      rw [ih a (l.copy a b) hrest]
      cases l with
      | bBitVec_32 k =>
        have hk : k ≠ ._EDSCR := fun e => hne (e ▸ rfl)
        simp [Loc.copy, Register._EDSCR, Regs.ref_BitVec_32, RegMap.set, Ne.symm hk]
      | field f => cases f <;> rfl
      | pstate f => cases f <;> rfl
      | _ => rfl
  calc edscrP t = Register._EDSCR.get (fp.restore default t.regs) :=
        (hsave fp default t.regs hnot).symm
    _ = Register._EDSCR.get (fp.restore default s.regs) := congrArg Register._EDSCR.get h
    _ = edscrP s := hsave fp default s.regs hnot

private theorem isSecureEL2_edscr : Preserves edscrP (IsSecureEL2Enabled ()) := by
  intro s
  rw [IsaWitness.Std.Regime.isSecureEL2Enabled_run]
  simp only [stateOf, edscrP, IsaWitness.Std.Regime.isSecureEL2Enabled_regs]

private theorem ec_edscr {x : Exception}
    (hx : x = .Exception_Uncategorized ∨ x = .Exception_BranchTarget ∨
      x = .Exception_DataAbort) (el : BitVec 2) :
    Preserves edscrP (AArch64_ExceptionClass x el) := by
  rcases hx with rfl | rfl | rfl <;>
  · unfold AArch64_ExceptionClass
    simp only [Bind.bind]
    have hA32 : Preserves edscrP (UsingAArch32 ()) := fun s => by rw [usingAArch32_stateOf]
    repeat' first
      | with_reducible refine bind_preserves _ _ _ ?_ ?_
      | with_reducible refine ite_preserves _ _ _ _ ?_ ?_
      | with_reducible exact hA32
      | with_reducible exact assert_edscr _ _
      | solve | intro s; with_reducible rfl
      | intro value
    all_goals rfl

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

private theorem report1_edscr (e : ExceptionRecord)
    (hx : e.exceptype = .Exception_Uncategorized ∨ e.exceptype = .Exception_BranchTarget ∨
      e.exceptype = .Exception_DataAbort) :
    Preserves edscrP (reportAt1 e) := by
  have hSec : Preserves edscrP (CurrentSecurityState ()) :=
    fun s => congrArg (fun r : Regs => r.bank_BitVec_32 ._EDSCR) (currentSecurity_regs s)
  unfold reportAt1
  simp only [Bind.bind]
  repeat' first
    | with_reducible refine bind_preserves _ _ _ ?_ ?_
    | with_reducible refine ite_preserves _ _ _ _ ?_ ?_
    | with_reducible exact ec_edscr hx _
    | with_reducible exact isSecureEL2_edscr
    | with_reducible exact hSec
    | with_reducible exact pfarSet_edscr _ _
    | with_reducible exact assert_edscr _ _
    | solve | intro s; with_reducible rfl
    | intro value
  all_goals rfl

private theorem report2_edscr (e : ExceptionRecord)
    (hx : e.exceptype = .Exception_Uncategorized ∨ e.exceptype = .Exception_BranchTarget ∨
      e.exceptype = .Exception_DataAbort) :
    Preserves edscrP (reportAt2 e) := by
  have hSec : Preserves edscrP (CurrentSecurityState ()) :=
    fun s => congrArg (fun r : Regs => r.bank_BitVec_32 ._EDSCR) (currentSecurity_regs s)
  unfold reportAt2
  simp only [Bind.bind]
  repeat' first
    | with_reducible refine bind_preserves _ _ _ ?_ ?_
    | with_reducible refine ite_preserves _ _ _ _ ?_ ?_
    | with_reducible exact ec_edscr hx _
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

private theorem branchBuffer_edscr (ccu : BitVec 1) (cc : BitVec 14)
    (lastfailed transactional : BitVec 1) (kind : BitVec 6) (el : BitVec 2)
    (mispredict : BitVec 1) (valid : BitVec 2) (source target : BitVec 64) :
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
        (fun (exponent, cc) => pure (BitVec.addInt exponent 1, fdiv_int cc 2)) :
        SailM (BitVec 6 × Int)) :=
  IsaWitness.Std.Kit.Core.SourceLoopFrames.while_preserves _ _ _ _ _
    (fun _ _ => rfl) (fun _ _ => rfl)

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

private theorem brbeEntry_edscr (rec : ExceptionRecord)
    (hx : rec.exceptype = .Exception_Uncategorized ∨ rec.exceptype = .Exception_BranchTarget ∨
      rec.exceptype = .Exception_DataAbort)
    (ret address : BitVec 64) (el : BitVec 2) (trapped : Bool) :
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
  all_goals rcases hx with h | h | h <;> rw [h] <;> rfl

private noncomputable def reportAndRecord' (el : BitVec 2) (e : ExceptionRecord)
    (ret : BitVec 64) (vo : Int) (report : SailM Unit) : SailM Unit := do
  if !(e.exceptype == .Exception_IRQ || e.exceptype == .Exception_FIQ) then report else pure ()
  let hasBrb ← HaveBRBExt ()
  if hasBrb then
    let base ← VBAR_read el
    BRBEException e ret (Sail.BitVec.extractLsb base 63 11 +++ integer_subrange vo 10 0)
      el e.trappedsyscallinst
  else pure ()
  pure ()

theorem sctlrCurrent_regs' : Preserves (fun s : State => s.regs) (SCTLR_read__1 ()) := by
  intro s
  by_cases he : s.regs.PSTATE.EL = EL0
  · have hr := IsaWitness.Std.Regime.s1Regime0_cases s
    have hn : (s1Regime0 s).1 ≠ EL0 := by rcases hr with h | h | h <;> rw [h] <;> decide
    simp only [SCTLR_read__1, S1TranslationRegime__1, Bind.bind, EStateM.bind,
      show readReg Register.PSTATE s = .ok s.regs.PSTATE s from rfl, he,
      s1Regime0_run, sctlr_entry_run _ _ hn, stateOf]
    exact IsaWitness.Std.Regime.s1Regime0_regs s
  · rw [sctlr_current_entry_eq _ s rfl he, sctlr_entry_run _ s he]
    rfl

theorem seg4pre_edscr (el : BitVec 2) (hel : el = 1#2 ∨ el = 2#2) (e : ExceptionRecord)
    (hx : e.exceptype = .Exception_Uncategorized ∨ e.exceptype = .Exception_BranchTarget ∨
      e.exceptype = .Exception_DataAbort)
    (ret : BitVec 64) (vo : Int) : Preserves edscrP (seg4pre el e ret vo) := by
  have hstep : ∀ (report : SailM Unit), Preserves edscrP report →
      Preserves edscrP (reportAndRecord' el e ret vo report) := by
    intro report hr
    have hv : Preserves edscrP (VBAR_read el) :=
      fun s => congrArg (fun r : Regs => r.bank_BitVec_32 ._EDSCR) (vbar_regs el s)
    have hfeat : Preserves edscrP (HaveBRBExt ()) := fun _ => rfl
    have hbr (address : BitVec 64) :
        Preserves edscrP (BRBEException e ret address el e.trappedsyscallinst) :=
      brbeEntry_edscr e hx ret address el _
    simp only [reportAndRecord', Bind.bind]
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
  rcases hel with rfl | rfl
  · rw [seg4pre_at1]; exact hstep _ (report1_edscr e hx)
  · rw [seg4pre_at2]; exact hstep _ (report2_edscr e hx)


end IsaWitness.Std.Exception.TakeExceptionEdscr
