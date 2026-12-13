/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Defs.SpsrValues
public import IsaWitness.ModelIface.Arch.Exception.Defs.SpsrValues
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntrySegment
public import IsaWitness.ModelIface.Arch.Exception.Internal.FieldRun
public import IsaWitness.ModelIface.Arch.Exception.Feat
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
public import IsaWitness.ModelIface.Core.Tools.ReadCongr

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

-- CORE: the frozen SPSR choice and observed banked save preserve the exact bit pattern.
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.Exception
set_option autoImplicit false

omit hMF in
private def unchangedState (s : State) : State := s

set_option maxRecDepth 8192 in
source_success_projection_frame savedPsr_frame :
  (fun (_ : Unit) => GetPSRFromPSTATE .AArch64_NonDebugState 64) using unchangedState


private theorem spsrBti_observed {rec : ExceptionRecord} {p v : BitVec 64} {s t : State}
    (a64 : s.regs.PSTATE.nRW = 0#1) (ok : spsrBti rec p s = .ok v t) :
    ∃ zero : Bool, SavedBtypeDraw rec (featureAt s.regs .FEAT_BTI) s zero ∧
      v = if featureAt s.regs .FEAT_BTI && !btypePreservedList rec.exceptype && zero then
        Sail.BitVec.updateSubrange p 11 10 0b00#2 else p := by
  have bt : HaveBTIExt () s = .ok (featureAt s.regs .FEAT_BTI) s := haveBTIExt_query s
  cases b : featureAt s.regs .FEAT_BTI
  · unfold spsrBti at ok
    simp only [Bind.bind, EStateM.bind, bt, b, Bool.false_eq_true, ite_false, Pure.pure,
      EStateM.pure, EStateM.Result.ok.injEq] at ok
    exact ⟨false, rfl, ok.1.symm⟩
  · rcases usingAArch32_nrw0 s a64 with ua | ⟨m, ua⟩
    · unfold spsrBti at ok
      simp only [Bind.bind, EStateM.bind, bt, b, ua, ite_true, Bool.not_false, Pure.pure,
        EStateM.pure] at ok
      let discarded : SailM Bool := do let l ← occLabel 720; undefined_bool_at l ()
      have chain : (do
          let _ ← discarded
          let zero ← if btypePreservedList rec.exceptype then pure false else
            ConstrainUnpredictableBool .Unpredictable_ZEROBTYPE
          pure (if zero then Sail.BitVec.updateSubrange p 11 10 0b00#2 else p)) s = .ok v t := by
        by_cases keep : btypePreservedList rec.exceptype = true
        all_goals
          simp only [btypePreservedList, Bool.or_assoc] at keep
          simpa only [discarded, btypePreservedList, Bool.or_assoc, keep, Bool.false_eq_true,
              ite_true, ite_false,
            Bind.bind, EStateM.bind, Pure.pure, EStateM.pure] using ok
      obtain ⟨ignored, afterFixed, labelRun, rest⟩ := bind_ok chain
      cases keep : btypePreservedList rec.exceptype
      · simp only [keep, Bool.false_eq_true, ite_false] at rest
        obtain ⟨zero, afterDraw, drawRun, last⟩ := bind_ok rest
        simp only [Pure.pure, EStateM.pure, EStateM.Result.ok.injEq] at last
        refine ⟨zero, ?_, ?_⟩
        · simp only [SavedBtypeDraw, keep, Bool.not_false, Bool.true_and, ite_true]
          exact ⟨ignored, afterFixed, afterDraw, labelRun, drawRun⟩
        · simpa only [keep, Bool.not_false, Bool.true_and] using last.1.symm
      · simp only [keep, ite_true, Bind.bind, EStateM.bind, Pure.pure, EStateM.pure,
          Bool.false_eq_true, ite_false, EStateM.Result.ok.injEq] at rest
        refine ⟨false, ?_, ?_⟩
        · simp only [SavedBtypeDraw, keep, Bool.not_true, Bool.true_and, Bool.false_eq_true,
            ite_false]
        · simpa only [keep, Bool.not_true, Bool.true_and, Bool.false_and, Bool.false_eq_true,
            ite_false] using rest.1.symm
    · unfold spsrBti at ok
      simp only [Bind.bind, EStateM.bind, bt, b, ua, ite_true, reduceCtorEq] at ok

/-- A successful A64 save has the exact NV adjustment and the BTYPE choice made by the
source. This exposes the state before the source's two draw sites. -/
theorem spsrBlock_observed {el : BitVec 2} {rec : ExceptionRecord} {s t : State} {v : BitVec 64}
    (a64 : s.regs.PSTATE.nRW = 0#1) (ok : spsrBlock el rec s = .ok v t) :
    ∃ (psr : BitVec 64) (nv bti zero : Bool) (mid : State),
      Query (GetPSRFromPSTATE .AArch64_NonDebugState 64) s psr ∧
      nvAdjCond el s = .ok nv mid ∧
      Query (HaveBTIExt ()) s bti ∧ SavedBtypeDraw rec bti mid zero ∧
      v = (let staged := if nv then Sail.BitVec.updateSubrange psr 3 2 0b10#2 else psr
           if bti && !btypePreservedList rec.exceptype && zero then
             Sail.BitVec.updateSubrange staged 11 10 0b00#2 else staged) := by
  obtain ⟨psr, beforeNv, nv, mid, hpsr, _, hnv, hbt⟩ := spsrBlock_nv el rec s v t ok
  have same := savedPsr_frame () s psr beforeNv hpsr
  change beforeNv = s at same
  subst beforeNv
  have midFrame := nva_rmte el s
  rw [hnv] at midFrame
  have regs : mid.regs = s.regs := congrArg Prod.fst midFrame
  obtain ⟨zero, draw, value⟩ := spsrBti_observed (by rwa [regs]) hbt
  rw [regs] at draw value
  exact ⟨psr, nv, featureAt s.regs .FEAT_BTI, zero, mid, hpsr, hnv,
    haveBTIExt_query s, draw, value⟩


set_option maxRecDepth 8192 in
source_projection_frame voBlock_pst :
  (fun (el : BitVec 2) (off : Int) => voBlock el off) using pst

read_congr gpsr_values_congr : Drive.gpsr_spec

private theorem savedPsr_query_congr (a s : State) (pa : a.regs.PSTATE = s.regs.PSTATE)
    (feature : a.regs.FeatureImpl = s.regs.FeatureImpl)
    (a64 : s.regs.PSTATE.nRW = 0#1) {psr : BitVec 64}
    (atCut : Query (GetPSRFromPSTATE .AArch64_NonDebugState 64) a psr) :
    Query (GetPSRFromPSTATE .AArch64_NonDebugState 64) s psr := by
  have congruence : Kit.Tools.ReadCongr.OkCongr
      (GetPSRFromPSTATE .AArch64_NonDebugState 64 a)
      (GetPSRFromPSTATE .AArch64_NonDebugState 64 s) := by
    apply gpsr_values_congr a s <;> simp only [pa, feature, a64]
  obtain ⟨u, eqRun⟩ := congruence psr a atCut
  have same := savedPsr_frame () s psr u eqRun
  change u = s at same
  exact same ▸ eqRun

/-- The observed entry writes the exact saved SPSR bit pattern, including the source's
NV adjustment and conditionally drawn BTYPE. -/
theorem takeException_savedStatus_of_segment (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec
    64)
    (off : Int) (s : State) (hc : Iesb.EntryCtx el s) (hq : CatchQuiet s)
    (e : exception) (t : State) (h : EntrySeg2 el rec ret off s e t) :
    ∃ (psr : BitVec 64) (nv bti zero : Bool) (mid : State),
      Query (GetPSRFromPSTATE .AArch64_NonDebugState 64) s psr ∧
      QueryD (nvAdjCond el) s nv ∧
      Query (HaveBTIExt ()) s bti ∧ SavedBtypeDraw rec bti mid zero ∧
      t.regs.bank_BitVec_64 (spsrOf el) =
        (let staged := if nv then Sail.BitVec.updateSubrange psr 3 2 0b10#2 else psr
         if bti && !btypePreservedList rec.exceptype && zero then
           Sail.BitVec.updateSubrange staged 11 10 0b00#2 else staged) := by
  obtain ⟨s2, u, h2r, hmz, hs2⟩ := h
  have osecU : osec u = osec s := by
    have frame := mz_osec el s2
    rw [hmz] at frame
    exact frame.trans (by simp [osec, h2r])
  have pstateU : u.regs.PSTATE = s.regs.PSTATE := by
    have frame := mz_pstate el s2
    rw [hmz] at frame
    exact frame.trans (by simp [pst, h2r])
  have cfgU : cfg u = cfg s := by
    have frame := mz_cfg el s2
    rw [hmz] at frame
    exact frame.trans (by unfold cfg; rw [h2r])
  obtain ⟨vo, spsr, beforeSave, afterSave, hvo, hsave, _, saved, _⟩ :=
    seg2_trace el rec ret off u t e (by rw [osecU]; exact hq) hs2
  have pstateSave : beforeSave.regs.PSTATE = s.regs.PSTATE := by
    have frame := voBlock_pst el off u
    rw [hvo] at frame
    exact frame.trans pstateU
  have cfgSave : cfg beforeSave = cfg s := by
    have frame := voBlock_cfg el off u
    rw [hvo] at frame
    exact frame.trans cfgU
  have feature : beforeSave.regs.FeatureImpl = s.regs.FeatureImpl :=
    congrArg (fun q => q.2.2.1) cfgSave
  have a64 : beforeSave.regs.PSTATE.nRW = 0#1 := by rw [pstateSave]; exact hc.fromA64
  obtain ⟨psr, nv, bti, zero, mid, psrRead, nvRead, btiRead, draw, value⟩ :=
    spsrBlock_observed a64 hsave
  have btiEq : featureAt s.regs .FEAT_BTI = bti := by
    have h0 := haveBTIExt_query beforeSave
    unfold Query at btiRead h0
    rw [btiRead] at h0
    have eq : bti = featureAt beforeSave.regs .FEAT_BTI := (EStateM.Result.ok.inj h0).1
    unfold featureAt at eq ⊢
    simpa only [feature] using eq.symm
  refine ⟨psr, nv, bti, zero, mid, savedPsr_query_congr beforeSave s pstateSave feature hc.fromA64
      psrRead,
    nva_queryD el beforeSave s cfgSave nv mid nvRead, ?_, draw, saved.trans value⟩
  simpa only [btiEq] using haveBTIExt_query s

theorem takeException_savedStatus (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64)
    (off : Int) (s : State) (hc : EntryCtx el s) (hq : CatchQuiet s)
    (e : exception) (t : State) (h : AArch64_TakeException el rec ret off s = .error (.User e) t) :
    ∃ (psr : BitVec 64) (nv bti zero : Bool) (mid : State),
      Query (GetPSRFromPSTATE .AArch64_NonDebugState 64) s psr ∧
      QueryD (nvAdjCond el) s nv ∧
      Query (HaveBTIExt ()) s bti ∧ SavedBtypeDraw rec bti mid zero ∧
      t.regs.bank_BitVec_64 (spsrOf el) =
        (let staged := if nv then Sail.BitVec.updateSubrange psr 3 2 0b10#2 else psr
         if bti && !btypePreservedList rec.exceptype && zero then
           Sail.BitVec.updateSubrange staged 11 10 0b00#2 else staged) :=
  takeException_savedStatus_of_segment el rec ret off s (hc.iesb) hq e t
    (takeException_seg2 el rec ret off s hc e t h)



theorem QueryD.value_eq {α : Type} {m : SailM α} {s : State} {v w : α}
    (a : QueryD m s v) (b : QueryD m s w) : v = w := by
  obtain ⟨_, ha, _, _, _, _⟩ := a
  obtain ⟨_, hb, _, _, _, _⟩ := b
  rw [ha] at hb
  exact (EStateM.Result.ok.inj hb).1

/-- The SPSR receipt clause for the selected EntryQ. The BTYPE draw is supplied by the
observed save, leaving the unrelated exception draws to their own producers. -/
theorem takeException_spsr_receipt_of_segment (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec
    64) (off : Int)
    (s t : State) (e : exception) (ctx : Iesb.EntryCtx el s) (quiet : CatchQuiet s)
    (obs : EntrySeg2 el rec ret off s e t)
    (q : EntryQ) (reads : q.Reads el rec off s) :
    ∃ zero mid, SavedBtypeDraw rec q.bti mid zero ∧
      ∀ d : EntryDraws, d.zeroBtype = zero →
        t.regs.bank_BitVec_64 (spsrOf el) = entrySpsr q rec d := by
  obtain ⟨psr, nv, bti, zero, mid, pa, na, ba, drawn, saved⟩ :=
    takeException_savedStatus_of_segment el rec ret off s ctx quiet e t obs
  obtain ⟨qp, qb, _, _, _, _, _, _, _, _, _, _, qn, _⟩ := reads
  unfold Query at pa ba qp qb
  rw [pa] at qp
  rw [ba] at qb
  have ep := (EStateM.Result.ok.inj qp).1
  have eb := (EStateM.Result.ok.inj qb).1
  have en := na.value_eq qn
  refine ⟨zero, mid, eb ▸ drawn, fun d actual => ?_⟩
  simpa only [ep, eb, en, entrySpsr, actual, Bool.and_assoc] using saved

theorem takeException_spsr_receipt (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off :
    Int)
    (s t : State) (e : exception) (ctx : EntryCtx el s) (quiet : CatchQuiet s)
    (obs : AArch64_TakeException el rec ret off s = .error (.User e) t)
    (q : EntryQ) (reads : q.Reads el rec off s) :
    ∃ zero mid, SavedBtypeDraw rec q.bti mid zero ∧
      ∀ d : EntryDraws, d.zeroBtype = zero →
        t.regs.bank_BitVec_64 (spsrOf el) = entrySpsr q rec d :=
  takeException_spsr_receipt_of_segment el rec ret off s t e (ctx.iesb) quiet
    (takeException_seg2 el rec ret off s ctx e t obs) q reads

end IsaWitness.Std.Exception
