/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntrySegment
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryCuts
public import IsaWitness.ModelIface.Arch.Exception.Internal.HeadValues
public import IsaWitness.ModelIface.Arch.Exception.Internal.SpsrValues
public import IsaWitness.ModelIface.Arch.Exception.Internal.FieldReads
public import IsaWitness.ModelIface.Arch.Exception.Internal.PostValuesEarly
public import IsaWitness.ModelIface.Arch.Exception.Internal.PostValuesTail

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

-- CORE: connect the source-observed entry cuts to the PSTATE value receipt.
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.Exception
set_option autoImplicit false

omit hMF in
/-- The query observations used by the PSTATE component of the entry receipt. -/
structure EntryPstateReads (q : EntryQ) (el : BitVec 2) (s : State) : Prop where
  gcs : Query (HaveGCS ()) s q.gcs
  exlock : q.gcs = true → s.regs.PSTATE.EL = el → QueryD (GetCurrentEXLOCKEN ()) s q.exlocken
  nmi : QueryD (nmiCond el) (entryView el s) q.nmi
  pan : QueryD panCond (entryView el s) q.panSet
  sctlr : QueryD (SCTLR_read el) s q.sctlr
  uao : Query (HaveUAOExt ()) s q.uao
  bti : Query (HaveBTIExt ()) s q.bti
  ssbs : Query (HaveSSBSExt ()) s q.ssbs
  mte : Query (HaveMTEExt ()) s q.mte

theorem EntryQ.Reads.pstate {q : EntryQ} {el : BitVec 2} {rec : ExceptionRecord}
    {off : Int} {s : State} (h : q.Reads el rec off s) : EntryPstateReads q el s := by
  obtain ⟨_, bti, _, uao, ssbs, mte, gcs, sctlr, _, _, _, _, _, _, exlock, nmi, pan⟩ := h
  exact ⟨gcs, exlock, nmi, pan, sctlr, uao, bti, ssbs, mte⟩

private theorem entrySctlr_congr (el : BitVec 2) {a b : State}
    (h : cfgR a = cfgR b) (h3 : entrySctlr3 a = entrySctlr3 b) :
    entrySctlr el a.regs = entrySctlr el b.regs := by
  unfold entrySctlr
  split
  · exact congrArg (fun q => q.2.2.2.2.1) h
  · split
    · exact congrArg (fun q => q.2.2.2.2.2.1) h
    · exact h3

private theorem feature_cfgR {a b : State} (h : cfgR a = cfgR b) (f : Feature) :
    featureAt a.regs f = featureAt b.regs f := by
  unfold cfgR cfg at h
  have map : a.regs.FeatureImpl = b.regs.FeatureImpl := congrArg Prod.fst h
  unfold featureAt
  rw [map]

private theorem head5_pstate {el : BitVec 2} {q : EntryQ} {s u v : State}
    {rec : ExceptionRecord} {ret spsr : BitVec 64} {off vo : Int}
    (reads : EntryPstateReads q el s) (ps : u.regs.PSTATE = s.regs.PSTATE) (config : cfg u = cfg s)
    (head : head5 el rec ret off false false vo spsr u = .ok () v) :
    v.regs.PSTATE =
        { entryExlock s.regs.PSTATE el q.gcs q.exlocken with EL := el, nRW := 0#1, SP := 1#1 } := by
  obtain ⟨gcs, enabled, hg, hex, _, written, _, _⟩ :=
    head5_observed el rec ret off false vo spsr u v head
  have feature := feature_cfgR (congrArg (fun p => p.2.2) config) .FEAT_GCS
  have actual : gcs = q.gcs :=
    (query_feat .FEAT_GCS _ _ hg).symm.trans (feature.trans (query_feat .FEAT_GCS _ _ reads.gcs))
  subst gcs
  rw [written, ps]
  by_cases hgcs : q.gcs = true
  · by_cases same : s.regs.PSTATE.EL = el
    · obtain ⟨z, hx, _, _, _, _⟩ := hex hgcs (by rwa [ps])
      have aliased := exl_queryD u s config enabled z hx
      rw [QueryD.value_eq aliased (reads.exlock hgcs same)]
    · have neq : (s.regs.PSTATE.EL == el) = false := beq_eq_false_iff_ne.mpr same
      simp only [entryExlock, hgcs, neq, Bool.false_and, Bool.false_eq_true, ite_true, ite_false]
  · have disabled : q.gcs = false := by
      cases e : q.gcs
      · rfl
      · exact (hgcs e).elim
    simp only [entryExlock, disabled, Bool.false_eq_true, ite_false]

private theorem entryPstate_formula (q : EntryQ) (el : BitVec 2) (p : ProcState) :
    pstateTailUpdate
      (post5EarlyPstate
        { entryExlock p el q.gcs q.exlocken with EL := el, nRW := 0#1, SP := 1#1 }
        (if q.nmi then some q.sctlr else none) q.panSet)
      q.uao q.bti q.ssbs q.mte q.sctlr = entryPState q el p := by
  cases hn : q.nmi <;>
    simp only [hn, ite_true, ite_false, Bool.false_eq_true, pstateTailUpdate, post5EarlyPstate,
      entryPState, entryExlock, Option.elim_none, Option.elim_some] <;> rfl

set_option maxHeartbeats 900000 in
/-- The PSTATE clause of a successful observed A64 exception entry. -/
theorem takeException_pstate_of_segment (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64)
    (off : Int)
    (s t : State) (e : exception) (ctx : Iesb.EntryCtx el s) (quiet : CatchQuiet s)
    (observed : EntrySeg2 el rec ret off s e t)
    (q : EntryQ) (reads : EntryPstateReads q el s) :
    t.regs.PSTATE = entryPState q el s.regs.PSTATE := by
  obtain ⟨s2, u, vo, u3, spsr, u3p, recp, u4, u5, u6, initial, mz, voRun, spRun, _,
    pre, head, post, final, _, _⟩ := takeException_cuts_of_segment el rec ret off s ctx quiet e t
        observed
  have oldPstate : u4.regs.PSTATE = s.regs.PSTATE :=
    (seg4pre_pst el recp ret vo u3p () u4 pre).trans
    ((spsr_pst el rec u3 spsr u3p spRun).trans (by
      have uv := voBlock_pst el off u
      rw [voRun] at uv
      have p := mz_pstate el s2
      rw [mz] at p
      exact uv.trans (p.trans (congrArg Regs.PSTATE initial))))
  have oldCfg : cfg u4 = cfg s := by
    have cm := mz_cfg el s2
    have cv := voBlock_cfg el off u
    have cs := spsrBlock_cfg el rec u3
    have cp := seg4pre_cfg el recp ret vo u3p
    rw [mz] at cm
    rw [voRun] at cv
    rw [spRun] at cs
    rw [pre] at cp
    exact cp.trans (cs.trans (cv.trans (cm.trans (cfg_regs s2 s initial))))
  have ctl3 : entrySctlr3 u5 = entrySctlr3 s :=
    (head5_sctlr3 el recp ret off vo spsr u4 () u5 head).trans
    ((seg4pre_sctlr3 el recp ret vo u3p () u4 pre).trans
      ((spsr_sctlr3 el rec u3 spsr u3p spRun).trans
      ((vo_sctlr3 el off u vo u3 voRun).trans
      ((mz_sctlr3 el s2 () u mz).trans (by unfold entrySctlr3; rw [initial])))))
  have preTail := head5_pstate reads oldPstate oldCfg head
  have targetEL : u5.regs.PSTATE.EL = el := by rw [preTail]
  have targetA64 : u5.regs.PSTATE.nRW = 0#1 := by rw [preTail]
  have controls : cfgR u5 = cfgR s := by
    have cf := head5_cfgR el recp ret off vo spsr u4
    rw [head] at cf
    exact cf.trans (congrArg (fun z => z.2.2) oldCfg)
  have viewCfg : cfg u5 = cfg (entryView el s) :=
    cfg_entryView el u5 s targetEL targetA64 (congrArg Prod.fst controls) (congrArg Prod.snd
        controls)
  obtain ⟨cut, nmiCut, nmi, pan, ctrl, cn, sn, cc, sc, rn, rp, active, readCtrl, early, last⟩ :=
    post5_early_values el recp ret off vo spsr u5 u6 post
  obtain ⟨nvState, nm, _, _, _, _⟩ := rn
  obtain ⟨paState, pm, _, _, _, _⟩ := rp
  have nmiEq := QueryD.value_eq (nmi_queryD el u5 (entryView el s) viewCfg nmi nvState nm) reads.nmi
  have panEq := QueryD.value_eq (pan_queryD u5 (entryView el s) viewCfg pan paState pm) reads.pan
  have sctlr : entrySctlr el s.regs = q.sctlr := by
    obtain ⟨_, hRead, _, _, _, _⟩ := reads.sctlr
    rw [sctlr_entry_run el s ctx.el_ne0] at hRead
    exact (EStateM.Result.ok.inj hRead).1
  have eqCtrl : ctrl = if q.nmi then some q.sctlr else none := by
    cases ctrl with
    | none =>
      have nq : q.nmi = false := nmiEq.symm.trans active.symm
      simp only [nq, Bool.false_eq_true, ite_false]
    | some word =>
      have nq : q.nmi = true := nmiEq.symm.trans active.symm
      obtain ⟨_, hRead⟩ := readCtrl word rfl
      have eN : nmiCut.regs.PSTATE.EL = el := (congrArg Prod.fst cn).trans targetEL
      have bank := entrySctlr_congr el ((congrArg (fun q => q.2.2) cn).trans controls) (sn.trans
          ctl3)
      rw [sctlr_current_entry_eq el nmiCut eN ctx.el_ne0,
          sctlr_entry_run el nmiCut ctx.el_ne0, bank, sctlr] at hRead
      simp only [nq, ite_true, (EStateM.Result.ok.inj hRead).1.symm]
  rw [p5R_split] at last
  obtain ⟨_, lastP, pDone, vDone⟩ := bind_ok last
  have cutEl : cut.regs.PSTATE.EL = el := (congrArg Prod.fst cc).trans targetEL
  have cutNe : cut.regs.PSTATE.EL ≠ EL0 := by rw [cutEl]; exact ctx.el_ne0
  have bCut : cfgR cut = cfgR s := (congrArg (fun q => q.2.2) cc).trans controls
  have sCut := entrySctlr_congr el bCut (sc.trans ctl3)
  have fCut (f : Feature) := feature_cfgR bCut f
  have finish := pstateTail_value cut lastP cutNe pDone
  have vec := vecTail_pstate vo lastP () u6 vDone
  change u6.regs.PSTATE = lastP.regs.PSTATE at vec
  have fq1 := query_feat .FEAT_UAO _ _ reads.uao
  have fq2 := query_feat .FEAT_BTI _ _ reads.bti
  have fq3 := query_feat .FEAT_SSBS _ _ reads.ssbs
  have fq4 := query_feat .FEAT_MTE _ _ reads.mte
  rw [final, vec, finish, cutEl, sCut, sctlr, early, eqCtrl, panEq, preTail]
  unfold post5TailPstate
  rw [fCut .FEAT_UAO, fCut .FEAT_BTI, fCut .FEAT_SSBS, fCut .FEAT_MTE, fq1, fq2, fq3, fq4]
  exact entryPstate_formula q el s.regs.PSTATE

theorem takeException_pstate (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int)
    (s t : State) (e : exception) (ctx : EntryCtx el s) (quiet : CatchQuiet s)
    (observed : AArch64_TakeException el rec ret off s = .error (.User e) t)
    (q : EntryQ) (reads : EntryPstateReads q el s) :
    t.regs.PSTATE = entryPState q el s.regs.PSTATE :=
  takeException_pstate_of_segment el rec ret off s t e (ctx.iesb) quiet
    (takeException_seg2 el rec ret off s ctx e t observed) q reads

private theorem projectPstateIf {α : Type} (project : ProcState → α)
    (b : Bool) (x y : ProcState) :
    project (if b then x else y) = if b then project x else project y := by
  cases b <;> rfl

/-- The PSTATE receipt clause with the original NZCV fields named explicitly. -/
theorem takeException_pstate_receipt_of_segment (el : BitVec 2) (rec : ExceptionRecord) (ret :
    BitVec 64) (off : Int)
    (s t : State) (e : exception) (ctx : Iesb.EntryCtx el s) (quiet : CatchQuiet s)
    (observed : EntrySeg2 el rec ret off s e t)
    (q : EntryQ) (reads : q.Reads el rec off s) :
    t.regs.PSTATE = { entryPState q el s.regs.PSTATE with
      N := s.regs.PSTATE.N, Z := s.regs.PSTATE.Z, C := s.regs.PSTATE.C, V := s.regs.PSTATE.V } := by
  rw [takeException_pstate_of_segment el rec ret off s t e ctx quiet observed q reads.pstate]
  have nzcv :
      (entryPState q el s.regs.PSTATE).N = s.regs.PSTATE.N ∧
      (entryPState q el s.regs.PSTATE).Z = s.regs.PSTATE.Z ∧
      (entryPState q el s.regs.PSTATE).C = s.regs.PSTATE.C ∧
      (entryPState q el s.regs.PSTATE).V = s.regs.PSTATE.V := by
    simp only [entryPState, projectPstateIf ProcState.N, projectPstateIf ProcState.Z,
      projectPstateIf ProcState.C, projectPstateIf ProcState.V, ite_self]
    exact ⟨by trivial, by trivial, by trivial, by trivial⟩
  let p := entryPState q el s.regs.PSTATE
  change p = { p with N := s.regs.PSTATE.N, Z := s.regs.PSTATE.Z, C := s.regs.PSTATE.C, V :=
                        s.regs.PSTATE.V }
  obtain ⟨hn, hz, hc, hv⟩ := nzcv
  change p.N = _ at hn
  change p.Z = _ at hz
  change p.C = _ at hc
  change p.V = _ at hv
  rw [← hn, ← hz, ← hc, ← hv]

theorem takeException_pstate_receipt (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off
    : Int)
    (s t : State) (e : exception) (ctx : EntryCtx el s) (quiet : CatchQuiet s)
    (observed : AArch64_TakeException el rec ret off s = .error (.User e) t)
    (q : EntryQ) (reads : q.Reads el rec off s) :
    t.regs.PSTATE = { entryPState q el s.regs.PSTATE with
      N := s.regs.PSTATE.N, Z := s.regs.PSTATE.Z, C := s.regs.PSTATE.C, V := s.regs.PSTATE.V } :=
  takeException_pstate_receipt_of_segment el rec ret off s t e (ctx.iesb) quiet
    (takeException_seg2 el rec ret off s ctx e t observed) q reads

end IsaWitness.Std.Exception
