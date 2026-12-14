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
public import IsaWitness.ModelIface.Arch.Exception.Internal.TakeExceptionEdscrSeg4
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SourceLoopFrames

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.Std.Exception.Iesb
open IsaWitness.Std.Kit.Core.ObservationFrame

namespace IsaWitness.Std.Exception.TakeExceptionEdscr
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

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
          (fun s => congrArg (fun r : Regs => r.bank_BitVec_32 ._EDSCR) (sctlrCurrent_regs' s))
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
    fun s => congrArg (fun r : Regs => r.bank_BitVec_32 ._EDSCR) (sctlrCurrent_regs' s)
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
      (fun s => congrArg (fun r : Regs => r.bank_BitVec_32 ._EDSCR)
        (congrArg Prod.fst (nmi_rmte el s))) fun b =>
    bind_preserves edscrP _ _ (hp_p5N b) fun _ =>
    bind_preserves edscrP _ _ hp_p5M fun _ =>
    bind_preserves edscrP _ _
      (fun s => congrArg (fun r : Regs => r.bank_BitVec_32 ._EDSCR)
        (congrArg Prod.fst (pan_rmte s))) fun c =>
    bind_preserves edscrP _ _ (hp_p5P c) fun _ =>
    bind_preserves edscrP _ _ hp_tail fun _ => hp_vec

public theorem takeException_preserves_edscr
    (el : BitVec 2) (hel : el = 1#2 ∨ el = 2#2) (rec : ExceptionRecord)
    (hkind : rec.exceptype = .Exception_Uncategorized ∨ rec.exceptype = .Exception_BranchTarget ∨
      rec.exceptype = .Exception_DataAbort)
    (ret : BitVec 64) (off : Int) (s t : State) (hc : Iesb.EntryCtx el s) (hq : CatchQuiet s)
    (hrun : AArch64_TakeException el rec ret off s =
      .error (.User (.Error_ExceptionTaken ())) t) :
    Register._EDSCR.get t.regs = Register._EDSCR.get s.regs := by
  have hne : el ≠ 0#2 := by rcases hel with rfl | rfl <;> decide
  obtain ⟨s2, u, w, hr, hm, hs, same⟩ :=
    takeException_segment el rec ret off s t hc hq (.Error_ExceptionTaken ()) hrun
  obtain ⟨s2', u', vo, u3, spsr, u3', rec', u4, u5, u6, hs2', hu', hu3, hu3', hrec', h4, h5, h6,
    hw6, -, -⟩ := takeException_cuts_of_segment el rec ret off s hc hq (.Error_ExceptionTaken ()) w
      ⟨s2, u, hr, hm, hs⟩
  have hkind' : rec'.exceptype = .Exception_Uncategorized ∨
      rec'.exceptype = .Exception_BranchTarget ∨ rec'.exceptype = .Exception_DataAbort := by
    rw [hrec']; unfold entryExc
    have hne3 : (el == 3#2) = false := by rcases hel with rfl | rfl <;> decide
    simp only [hne3, Bool.and_false, Bool.false_eq_true, ↓reduceIte]; exact hkind
  have h1 : edscrP u' = edscrP s2' := edscr_of_restore (by decide) (mz_sve el) hu'
  have h2 : edscrP u3 = edscrP u' := by
    have h := voBlock_regs el off u'; rw [hu3] at h
    exact congrArg (fun r : Regs => Register._EDSCR.get r) h
  have h3 : edscrP u3' = edscrP u3 := by
    have h := spsrBlock_regs el rec u3; rw [hu3'] at h
    exact congrArg (fun r : Regs => Register._EDSCR.get r) h
  have h4' : edscrP u4 = edscrP u3' := by
    have hp := seg4pre_edscr el hel rec' hkind' ret vo u3'; rw [h4] at hp; exact hp
  have hnot_save : Loc.bBitVec_32 ._EDSCR ∉ saveFootprint el := by
    rcases hel with rfl | rfl <;> decide
  have h5' : edscrP u5 = edscrP u4 :=
    edscr_of_restore hnot_save (head5_save el hne rec' ret off false vo spsr) h5
  have h6' : edscrP u6 = edscrP u5 := by
    have hp := post5_edscr el rec' ret off vo spsr u5; rw [h6] at hp; exact hp
  have htregs : t.regs = u6.regs := (congrArg Prod.fst same).trans hw6
  change edscrP t = edscrP s
  calc edscrP t = edscrP u6 := congrArg (fun r : Regs => Register._EDSCR.get r) htregs
    _ = edscrP s2' := h6'.trans (h5'.trans (h4'.trans (h3.trans (h2.trans h1))))
    _ = edscrP s := congrArg (fun r : Regs => Register._EDSCR.get r) hs2'

end IsaWitness.Std.Exception.TakeExceptionEdscr
