/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryIesbAssembly
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryReportEl1Frame
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryReportEl2Frame
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryReportEl3Frame
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryBranchReads
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryBrbeFrame
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryPostFrame
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntrySaveFrame
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntrySveFrame
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryVectorOffsetFrame
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntrySpsrFrame
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryRestore
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryCuts
public import IsaWitness.ModelIface.Arch.Exception.Internal.Entry
@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
noncomputable section

/-! Compose the source segment frames into the IESB-inclusive exception-entry receipt. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Core.ObservationFrame
open IsaWitness.Std.UserView.LocAlg
namespace IsaWitness.Std.Exception.Iesb

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 350000

omit hMF in
private abbrev reportProj (el : BitVec 2) (s : State) :=
  (reportFootprint el).restore default s.regs

omit hMF in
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

set_option maxHeartbeats 2500000 in
private theorem report_disjoint (el : BitVec 2) (hel : el ≠ 0#2) : (reportFootprint el).Pairwise
    Disj := by
  unfold Disj
  rcases el_cases el hel with rfl | rfl | rfl <;> decide

-- Compose frames without expanding the full register fold.
attribute [local irreducible] Footprint.restore

private theorem reportAndRecord_frame (el : BitVec 2) (hel : el ≠ 0#2) (e : ExceptionRecord)
    (ret : BitVec 64) (vo : Int) (report : SailM Unit) (hr : Preserves (reportProj el) report) :
    Preserves (reportProj el) (reportAndRecord el e ret vo report) := by
  have hd := report_disjoint el hel
  have hs : brbeFp ⊆ reportFootprint el := by
    intro loc mem
    exact List.mem_append_right _ mem
  have hbr (address : BitVec 64) :
      Preserves (reportProj el) (BRBEException e ret address el e.trappedsyscallinst) :=
    preserves_restore_mono (by decide) (by decide) hs hd (brbeEntry_frame e ret address el _)
  have hv : Preserves (reportProj el) (VBAR_read el) :=
    fun s => congrArg ((reportFootprint el).restore default) (vbar_regs el s)
  have hfeat : Preserves (reportProj el) (HaveBRBExt ()) := fun _ => rfl
  simp only [reportAndRecord, Bind.bind]
  repeat' first
    | with_reducible refine bind_preserves _ _ _ ?_ ?_
    | with_reducible refine ite_preserves _ _ _ _ ?_ ?_
    | with_reducible assumption
    | with_reducible exact hbr _
    | intro value
  all_goals first | exact hbr _ _ | rfl

private theorem seg4pre_frame (el : BitVec 2) (hel : el ≠ 0#2) (e : ExceptionRecord)
    (ret : BitVec 64) (vo : Int) : Preserves (reportProj el) (seg4pre el e ret vo) := by
  rcases el_cases el hel with rfl | rfl | rfl
  · rw [seg4pre_at1]
    exact reportAndRecord_frame _ (by decide) e ret vo _ (report_frame1 e)
  · rw [seg4pre_at2]
    exact reportAndRecord_frame _ (by decide) e ret vo _ (report_frame2 e)
  · rw [seg4pre_at3]
    exact reportAndRecord_frame _ (by decide) e ret vo _ (report_frame3 e)

private theorem segment_restore (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64)
    (off : Int) (s : State) (hc : EntryCtx el s) (hq : CatchQuiet s) (e : exception) (t : State)
    (h : EntrySeg2 el rec ret off s e t) :
    (entryFootprint el (entrySub.sve ++ entrySub.brbe ++ entrySub.spe)).restore s.regs t.regs =
        s.regs := by
  obtain ⟨s2, u, vo, u3, spsr, u3', rec', u4, u5, u6, h2, hmz, hvo, hsp, -, h4, h5, h6, ht, -, -⟩ :=
    takeException_cuts_of_segment el rec ret off s hc hq e t h
  let fp := entryFootprint el (sveFp ++ brbeFp ++ speSub)
  have hd : fp.Pairwise Disj := entryFootprint_pairwise el hc.el_ne0
  have r1 := seg_restore sveFp fp sveFootprint_pairwise sveFootprint_nodup (sveFootprint_subset el
      hc.el_ne0)
    hd (mz_sve el) hmz
  have r2 := seg_restore_regs fp (voBlock_regs el off) hvo
  have r3 := seg_restore_regs fp (spsrBlock_regs el rec) hsp
  have r4 := seg_restore (reportFootprint el) fp (reportFootprint_pairwise el hc.el_ne0)
    (reportFootprint_nodup el hc.el_ne0) (reportFootprint_subset el hc.el_ne0) hd
    (seg4pre_frame el hc.el_ne0 rec' ret vo) h4
  have r5 := seg_restore (saveFootprint el) fp (saveFootprint_pairwise el hc.el_ne0)
    (saveFootprint_nodup el hc.el_ne0) (saveFootprint_subset el hc.el_ne0) hd
    (head5_save el hc.el_ne0 rec' ret off false vo spsr) h5
  have r6 := seg_restore postFootprint fp postFootprint_pairwise postFootprint_nodup
      (postFootprint_subset el hc.el_ne0)
    hd (post5_post el rec' ret off vo spsr) h6
  change fp.restore s.regs t.regs = s.regs
  rw [ht, ← h2]
  have chain := restore_trans hd _ _ _ r1 r2
  have chain := restore_trans hd _ _ _ chain r3
  have chain := restore_trans hd _ _ _ chain r4
  have chain := restore_trans hd _ _ _ chain r5
  exact restore_trans hd _ _ _ chain r6

/-- Ordinary AArch64 exception entry gives the register and memory receipt, including with IESB
  enabled. -/
public theorem takeException_observed : TakeExceptionObserved entrySub :=
  takeException_observed_of_segment_restore entrySub segment_restore

/-- The completed footprint contract also discharges the original exception-entry interface. -/
public theorem entry_footprintRestore : FootprintRestore entrySub := by
  intro el rec ret off s hc hq e t h
  obtain ⟨_, _, _, _, _, _, _, _, footprint, _, _⟩ :=
    ((takeException_observed el rec ret off s hc.iesb hq).2 e t h).2
  exact footprint


end IsaWitness.Std.Exception.Iesb
