/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Fetch.Internal.Receipt.Transport
public import IsaWitness.ModelIface.Arch.Exception.Internal.Entry
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntryInterruptRoutes
public import IsaWitness.ModelIface.Arch.Exception.Internal.BranchAddrCongr
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryReadRuns
public import IsaWitness.ModelIface.Arch.Exception.Internal.SpsrValues
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.AbortHandoff
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.TopFrame
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Run
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
variable [hAH : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortHandoff.Facts.Part1]
variable [hTF : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts]
variable [IsaWitness.ModelIface.Arch.Fetch.Internal.Receipt.Lo32.Open]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Exception.Iesb
open IsaWitness.Std.Regime IsaWitness.Std.Translate.Proof
open IsaWitness.Std.UserView.LocAlg

namespace IsaWitness.ModelIface.Arch.S3Interrupt
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 2500000

private theorem excSyndrome_keeps (e : Exception) (t : State) :
    ∃ r : ExceptionRecord, IsaWitness.Std.Exception.Drive.Keeps (ExceptionSyndrome e) t r ∧
      r.exceptype = e ∧ r.syndrome = 0 :=
  ⟨_, ⟨_, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

theorem virtualSErrorCut_frame (s : State) (el0 : s.regs.PSTATE.EL = EL0)
    (no32 : noAArch32Above s.regs) (ras : featureAt s.regs .FEAT_RAS = true)
    (enabled : (el2Enabled s).1 = true)
    (tge : _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s.regs) = 0#1)
    (routed : _get_HCR_EL2_Type_AMO (Register.HCR_EL2.get s.regs) = 1#1) :
    ∃ (entry : State) (rec : ExceptionRecord),
      rec.exceptype = .Exception_SError ∧
      entry.regs = Register.HCR_EL2.set (Sail.BitVec.updateSubrange (Register.HCR_EL2.get s.regs) 8
        8 0#1) s.regs ∧
      entry.mem = s.mem ∧ entry.tags = s.tags ∧ entry.events = s.events ∧
      ∀ next : BitVec 2 → ExceptionRecord → BitVec 64 → Int → SailM Unit,
        virtualSErrorRoute next () s = next EL1 rec s.regs._PC 0x180 entry := by
  obtain ⟨_, drawn, hDraw, ds, dm, dt, de⟩ := Drive.keeps_occ_draw 2420
    (fun l => (undefined_bool_at l () : SailM Bool)) (fun _ t => ⟨_, rfl⟩) s
  simp only [bind, EStateM.bind] at hDraw
  let u := (el2Enabled drawn).2
  have en : EL2Enabled () drawn = .ok true u := by
    rw [el2Enabled_run, hAH.el2Enabled_congr s drawn ds no32.2.2, enabled]
  have us : u.regs = s.regs := (Regime.el2Enabled_regs drawn).trans ds
  have uf := hTF.el2Enabled_frame drawn
  have um : u.mem = s.mem := uf.2.1.trans dm
  have ut : u.tags = s.tags := uf.2.2.2.2.2.2.trans dt
  have pc := thisInstrAddr_run u
  rw [us] at pc
  obtain ⟨rec, ⟨made, hRec, mr, mm, mt, me⟩, hKind, _⟩ := excSyndrome_keeps .Exception_SError u
  have ms := mr.trans us
  have queryRas : HaveRASExt () made = .ok true made := by
    unfold HaveRASExt
    exact (show featureAt made.regs .FEAT_RAS = true by rwa [ms]) ▸ isFeatureImplemented_query
      .FEAT_RAS made
  let vse := Register.VSESR_EL2.get s.regs
  let rec' := { rec with syndrome := (Sail.BitVec.updateSubrange
    (BitVec.update rec.syndrome 24 (Bit (_get_VSESR_EL2_Type_IDS vse))) 23 0
      (_get_VSESR_EL2_Type_ISS vse)) }
  have rV : readReg Register.VSESR_EL2 made = .ok vse made := by
    rw [show vse = Register.VSESR_EL2.get made.regs by rw [ms]]; rfl
  let atClear := (elUsing EL2 made).2
  have hEl : ELUsingAArch32 EL2 made = .ok false atClear := by
    rw [elUsing_run _ _ (by decide), elUsing_false _ _ (ms ▸ no32) (by decide)]
  have cs : atClear.regs = s.regs := (elUsing_regs EL2 made).trans ms
  have hElFrame := hTF.elUsing_frame EL2 made
  have cm : atClear.mem = s.mem := hElFrame.2.1.trans (mm.trans um)
  have ct : atClear.tags = s.tags := hElFrame.2.2.2.2.2.2.trans (mt.trans ut)
  let entry : State :=
    { atClear with regs := Register.HCR_EL2.set (Sail.BitVec.updateSubrange (Register.HCR_EL2.get
      s.regs) 8 8 0#1) s.regs }
  have rC : readReg Register.HCR_EL2 atClear = .ok (Register.HCR_EL2.get s.regs) atClear := by
    rw [← cs]; rfl
  have write : writeReg Register.HCR_EL2 (Sail.BitVec.updateSubrange (Register.HCR_EL2.get s.regs) 8
    8 0#1) atClear =
      .ok () entry := by unfold entry; rw [← cs]; rfl
  have cleared : ClearPendingVirtualSError () made = .ok () entry := by
    simp only [ClearPendingVirtualSError, bind, EStateM.bind, hEl, Bool.false_eq_true, ite_false,
      rC, write]
  have ce := hElFrame.2.2.1.trans (me.trans (uf.2.2.1.trans de))
  refine ⟨entry, rec', hKind, rfl, cm, ct, ce, ?_⟩
  intro next
  have rP : readReg Register.PSTATE drawn = .ok s.regs.PSTATE drawn := by rw [← ds]; rfl
  have rH : readReg Register.HCR_EL2 u = .ok (Register.HCR_EL2.get s.regs) u := by rw [← us]; rfl
  have assertOk (msg : String) : (ArmFull.assert true msg : SailM Unit) u = .ok () u := rfl
  simp only [virtualSErrorRoute, bind, EStateM.bind, hDraw, rP, el0, beq_self_eq_true, ite_true, en,
    assertOk, rH, tge, routed, pc, hRec, queryRas, rV, pure_apply, cleared]
  rfl

theorem virtualSErrorCut_mem (s : State) (el0 : s.regs.PSTATE.EL = EL0)
    (no32 : noAArch32Above s.regs) (ras : featureAt s.regs .FEAT_RAS = true)
    (enabled : (el2Enabled s).1 = true)
    (tge : _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s.regs) = 0#1)
    (routed : _get_HCR_EL2_Type_AMO (Register.HCR_EL2.get s.regs) = 1#1) :
    ∃ (entry : State) (rec : ExceptionRecord),
      rec.exceptype = .Exception_SError ∧
      entry.regs = Register.HCR_EL2.set (Sail.BitVec.updateSubrange (Register.HCR_EL2.get s.regs) 8
        8 0#1) s.regs ∧
      entry.mem = s.mem ∧ entry.tags = s.tags ∧
      ∀ next : BitVec 2 → ExceptionRecord → BitVec 64 → Int → SailM Unit,
        virtualSErrorRoute next () s = next EL1 rec s.regs._PC 0x180 entry := by
  obtain ⟨entry, rec, kind, regs, mem, tags, _, route⟩ :=
    virtualSErrorCut_frame s el0 no32 ras enabled tge routed
  exact ⟨entry, rec, kind, regs, mem, tags, route⟩

private def effTbiEl1Val (va : BitVec 64) (r : Regs) : BitVec 1 :=
  let tbi := if (BitVec.setWidth 1 (BitVec.join1 [BitVec.access va 55]) == 1#1)
    then _get_TCR_EL1_Type_TBI1 (Register.TCR_EL1.get r)
    else _get_TCR_EL1_Type_TBI0 (Register.TCR_EL1.get r)
  let tbid := if featureAt r .FEAT_PAuth then
    if (BitVec.setWidth 1 (BitVec.join1 [BitVec.access va 55]) == 1#1)
    then _get_TCR_EL1_Type_TBID1 (Register.TCR_EL1.get r)
    else _get_TCR_EL1_Type_TBID0 (Register.TCR_EL1.get r)
  else 0#1
  if (tbi == 1#1) && ((!featureAt r .FEAT_PAuth) || (tbid == 0#1)) then 1#1 else 0#1

private def branchAddrEl1Val (va : BitVec 64) (r : Regs) : BitVec 64 :=
  if (effTbiEl1Val va r == 1#1) then
    if (BitVec.setWidth 1 (BitVec.join1 [BitVec.access va 55]) == 1#1)
    then sign_extend (Sail.BitVec.extractLsb va 55 0) 64
    else Sail.BitVec.zeroExtend (Sail.BitVec.extractLsb va 55 0) 64
  else va

/-- At `el = 1#2`, `EffectiveTBI va true 1#2` reads only `FeatureImpl` and `TCR_EL1` (independent of
  `HCR_EL2`). -/
private theorem effectiveTBI_el1_eval (va : BitVec 64) (s : State) (no32 : noAArch32Above s.regs) :
    ∃ t, EffectiveTBI va true 1#2 s = .ok (effTbiEl1Val va s.regs) t ∧ t.regs = s.regs := by
  unfold EffectiveTBI effTbiEl1Val
  obtain ⟨_, s1, h1, r1, _, _, _⟩ := Drive.keeps_occ_draw 567
    (fun l => (undefined_bitvector_at l 1 : SailM (BitVec 1))) (fun _ t => ⟨_, rfl⟩) s
  obtain ⟨_, s2, h2, r2, _, _, _⟩ := Drive.keeps_occ_draw 568
    (fun l => (undefined_bitvector_at l 1 : SailM (BitVec 1))) (fun _ t => ⟨_, rfl⟩) s1
  simp only [bind, EStateM.bind] at h1 h2
  have r2s : s2.regs = s.regs := r2.trans r1
  have hHave1 : HaveEL 1#2 s2 = .ok true s2 := by rw [Regime.haveEL_run]; rfl
  have hS1 : S1TranslationRegime 1#2 s2 = .ok 1#2 s2 := by rw [s1tr_ne0 1#2 (by decide)]; rfl
  have hEl1 : ELUsingAArch32 1#2 s2 = .ok false (elUsing 1#2 s2).2 := by
    rw [elUsing_run 1#2 s2 (by decide), elUsing_false 1#2 s2 (r2s ▸ no32) (by decide)]
  let s3 := (elUsing 1#2 s2).2
  have r3s : s3.regs = s.regs := (elUsing_regs 1#2 s2).trans r2s
  have hTcr : readReg Register.TCR_EL1 s3 = .ok (Register.TCR_EL1.get s.regs) s3 := by
    rw [← r3s]; rfl
  have hPac : HavePACExt () s3 = .ok (featureAt s.regs .FEAT_PAuth) s3 := by
    unfold HavePACExt
    rw [isFeatureImplemented_query .FEAT_PAuth s3, r3s]
  dsimp only [s3] at hTcr hPac
  refine ⟨s3, ?_, r3s⟩
  simp only [bind, EStateM.bind, h1, h2, hHave1, ArmFull.assert, PreSail.assert, ite_true,
    hS1, hEl1, Bool.not_false, show (1#2 == EL1) = true from rfl, hTcr, hPac,
    Bool.true_and, pure, EStateM.pure]
  cases (BitVec.setWidth 1 (BitVec.join1 [BitVec.access va 55]) == 1#1) <;>
    cases hP : featureAt s.regs .FEAT_PAuth <;>
    (try rw [hP] at hPac) <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, hTcr, hPac, bind, EStateM.bind, pure,
      EStateM.pure,
      Bool.not_false, Bool.not_true, Bool.true_or, Bool.false_or, Bool.or_false, Bool.and_true,
        Bool.and_false] <;>
    cases (_get_TCR_EL1_Type_TBI1 (Register.TCR_EL1.get s.regs) == 1#1) <;>
    cases (_get_TCR_EL1_Type_TBI0 (Register.TCR_EL1.get s.regs) == 1#1) <;>
    (try simp only [Bool.false_eq_true, ite_false, ite_true, hPac, bind, EStateM.bind, pure,
      EStateM.pure,
      Bool.not_false, Bool.not_true, Bool.true_or, Bool.false_or, Bool.or_false, Bool.and_true,
        Bool.and_false]) <;>
    rfl

/-- At `el = 1#2` from `EL0`, `AArch64_BranchAddr va 1#2` is independent of `HCR_EL2`. -/
private theorem branchAddr_el1_hcr (va : BitVec 64) (e s : State)
    (he : e.regs = Register.HCR_EL2.set (Sail.BitVec.updateSubrange (Register.HCR_EL2.get s.regs) 8
      8 0#1) s.regs)
    (hNo32 : noAArch32Above s.regs) (hAA64 : featureAt s.regs .FEAT_AA64EL0 = true)
    {v : BitVec 64} (h : QueryD (AArch64_BranchAddr va 1#2) (entryView 1#2 e) v) :
    QueryD (AArch64_BranchAddr va 1#2) (entryView 1#2 s) v := by
  have evalAt : ∀ (x : State), x.regs.PSTATE.EL = 1#2 → x.regs.PSTATE.nRW = 0#1 → noAArch32Above
    x.regs → featureAt x.regs .FEAT_AA64EL0 = true →
      ∃ t, AArch64_BranchAddr va 1#2 x = .ok (branchAddrEl1Val va x.regs) t ∧ t.regs = x.regs := by
    intro x hEL hRW hN32 h64
    have hU32 : UsingAArch32 () x = .ok false x := usingAArch32_false x hRW (by simp [haveAArch64,
      h64])
    have hS1 : S1TranslationRegime 1#2 x = .ok 1#2 x := by rw [s1tr_ne0 1#2 (by decide)]; rfl
    have hHave1 : HaveEL 1#2 x = .ok true x := by rw [Regime.haveEL_run]; rfl
    have hEl1 : ELUsingAArch32 1#2 x = .ok false (elUsing 1#2 x).2 := by
      rw [elUsing_run 1#2 x (by decide), elUsing_false 1#2 x hN32 (by decide)]
    let x1 := (elUsing 1#2 x).2
    have rx1 : x1.regs = x.regs := elUsing_regs 1#2 x
    obtain ⟨x2, hTbi, rx2⟩ := effectiveTBI_el1_eval va x1 (rx1 ▸ hN32)
    have rx2x : x2.regs = x.regs := rx2.trans rx1
    dsimp only [x1] at hTbi
    rw [rx1] at hTbi
    have hAddrTop : AddrTop va true 1#2 x = .ok (if (effTbiEl1Val va x.regs == 1#1) = true then (55
      : Int) else 63) x2 := by
      unfold AddrTop
      simp only [bind, EStateM.bind, hS1, hHave1, hEl1, ArmFull.assert, PreSail.assert, ite_true,
        Bool.not_false, Bool.false_eq_true, ite_false, hTbi, pure, EStateM.pure]
    refine ⟨x2, ?_, rx2x⟩
    unfold AArch64_BranchAddr branchAddrEl1Val
    cases hT : (effTbiEl1Val va x.regs == 1#1)
    · simp only [hT, Bool.false_eq_true, ite_false] at hAddrTop ⊢
      simp only [bind, EStateM.bind, hU32, Bool.not_false, ArmFull.assert, PreSail.assert, ite_true,
        hAddrTop, show ((63 : Int) == (63 : Int)) = true from rfl, pure, EStateM.pure]
    · simp only [hT, ite_true] at hAddrTop ⊢
      simp only [bind, EStateM.bind, hU32, Bool.not_false, ArmFull.assert, PreSail.assert, ite_true,
        hAddrTop, show ((55 : Int) == (63 : Int)) = false from rfl, Bool.false_eq_true, ite_false,
        show (((0 : Int) ≤b (55 : Int)) && ((55 : Int) <b (64 : Int))) = true from rfl,
        show ((1#2 == EL0) || (1#2 == EL1)) = true from rfl,
        show Int.toNatChecked (55 : Int) = 55 by decide, Bool.true_and, pure, EStateM.pure]
      have h55 : Int.toNatChecked 55 = 55 := by decide
      rw [h55]
  have hNo32E : noAArch32Above (entryView 1#2 e).regs := by
    unfold noAArch32Above at hNo32 ⊢; simp only [entryView, he, featureAt]; exact hNo32
  have hNo32S : noAArch32Above (entryView 1#2 s).regs := by
    unfold noAArch32Above at hNo32 ⊢; simp only [entryView, featureAt]; exact hNo32
  obtain ⟨te, hre, _⟩ := evalAt (entryView 1#2 e) rfl rfl hNo32E
    (by simp only [entryView, he, featureAt]; exact hAA64)
  obtain ⟨ts, hrs, _⟩ := evalAt (entryView 1#2 s) rfl rfl hNo32S
    (by simp only [entryView, featureAt]; exact hAA64)
  obtain ⟨ta, hta, _⟩ := h
  rw [hre] at hta
  have hv := (EStateM.Result.ok.inj hta).1
  have hEqVal : branchAddrEl1Val va (entryView 1#2 e).regs = branchAddrEl1Val va (entryView 1#2
    s).regs := by
    simp only [branchAddrEl1Val, effTbiEl1Val, entryView, he, featureAt,
      Register.TCR_EL1, Register.HCR_EL2, Regs.ref_BitVec_64, RegMap.set]
    rfl
  rw [← hEqVal, hv] at hrs
  have hrm := branchAddr_rmte va 1#2 (entryView 1#2 s)
  rw [hrs] at hrm
  have h1 := congrArg (fun p => p.1) hrm
  have h2 := congrArg (fun p => p.2.1) hrm
  have h3 := congrArg (fun p => p.2.2.1) hrm
  have h4 := congrArg (fun p => p.2.2.2) hrm
  exact ⟨ts, hrs, h1, h2, h3, h4⟩

/-- Transport `Iesb.Receipt` across `HCR_EL2.VSE := 0` for `virtualSError` (`el = 1#2`, `EL0`). -/
private theorem query_feat (x : SailM Bool) (f : Feature) (hrun : ∀ s : State, x s = .ok (featureAt
    s.regs f) s)
    {e s : State} (hF : e.regs.FeatureImpl = s.regs.FeatureImpl) {b : Bool} (h : Query x e
        b) : Query x s b := by
  unfold Query at h ⊢
  rw [hrun] at h ⊢
  have hb : featureAt e.regs f = b := (EStateM.Result.ok.inj h).1
  rw [← hb]
  unfold featureAt
  rw [hF]

private theorem sctlr_transport (el : BitVec 2) (hel : el ≠ 0#2) {e s : State}
    (hS1 : e.regs.bank_BitVec_64 .SCTLR_EL1 = s.regs.bank_BitVec_64 .SCTLR_EL1)
    (hS2 : e.regs.bank_BitVec_64 .SCTLR_EL2 = s.regs.bank_BitVec_64 .SCTLR_EL2)
    (hS3 : e.regs.bank_BitVec_64 .SCTLR_EL3 = s.regs.bank_BitVec_64 .SCTLR_EL3)
    {v : BitVec 64} (h : QueryD (SCTLR_read el) e v) : QueryD (SCTLR_read el) s v := by
  have hne : el ≠ EL0 := by simpa [EL0] using hel
  obtain ⟨ta, hrun, -⟩ := h
  rw [sctlr_entry_run el e hne] at hrun
  have hv : entrySctlr el e.regs = v := (EStateM.Result.ok.inj hrun).1
  refine ⟨bumpState 667 s, sctlr_entry_run el s hne |>.trans ?_, rfl, rfl, rfl, rfl⟩
  rw [← hv]
  congr 1
  unfold entrySctlr
  change (if el = EL1 then s.regs.bank_BitVec_64 .SCTLR_EL1 else
    if el = EL2 then s.regs.bank_BitVec_64 .SCTLR_EL2 else s.regs.bank_BitVec_64 .SCTLR_EL3) =
    (if el = EL1 then e.regs.bank_BitVec_64 .SCTLR_EL1 else
    if el = EL2 then e.regs.bank_BitVec_64 .SCTLR_EL2 else e.regs.bank_BitVec_64 .SCTLR_EL3)
  rw [hS1, hS2, hS3]

private def vbarOf (el : BitVec 2) (r : Regs) : BitVec 64 :=
  if el = EL1 then r.bank_BitVec_64 .VBAR_EL1 else
    if el = EL2 then r.bank_BitVec_64 .VBAR_EL2 else r.bank_BitVec_64 .VBAR_EL3

private theorem vbar_run (el : BitVec 2) (hel : el ≠ 0#2) (s : State) :
    VBAR_read el s = .ok (vbarOf el s.regs) (bumpState 706 s) := by
  rcases el_cases el hel with rfl | rfl | rfl <;>
  simp (config := { decide := true }) only [VBAR_read, bind, EStateM.bind, ArmFull.occLabel,
      occLabel_run,
      ArmFull.undefined_bitvector_at, PreSail.undefined_bitvector_at, PreSail.chooseAt, readReg,
          PreSail.readReg,
      get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, vbarOf, bumpState,
      ite_true, ite_false] <;> rfl

private theorem vbar_transport (el : BitVec 2) (hel : el ≠ 0#2) {e s : State}
    (h1 : e.regs.bank_BitVec_64 .VBAR_EL1 = s.regs.bank_BitVec_64 .VBAR_EL1)
    (h2 : e.regs.bank_BitVec_64 .VBAR_EL2 = s.regs.bank_BitVec_64 .VBAR_EL2)
    (h3 : e.regs.bank_BitVec_64 .VBAR_EL3 = s.regs.bank_BitVec_64 .VBAR_EL3)
    {v : BitVec 64} (h : QueryD (VBAR_read el) e v) : QueryD (VBAR_read el) s v := by
  obtain ⟨ta, hrun, -⟩ := h
  rw [vbar_run el hel e] at hrun
  have hv : vbarOf el e.regs = v := (EStateM.Result.ok.inj hrun).1
  refine ⟨bumpState 706 s, (vbar_run el hel s).trans ?_, rfl, rfl, rfl, rfl⟩
  rw [← hv]
  simp only [vbarOf, h1, h2, h3]

private theorem ba_transport (va : BitVec 64) (el : BitVec 2) (hel : el ≠ 0#2) {a b : State}
    (hb : baR a = baR b) {v : BitVec 64} (h : QueryD (AArch64_BranchAddr va el) a v) :
    QueryD (AArch64_BranchAddr va el) b v := by
  obtain ⟨ta, hrun, -⟩ := h
  exact queryD_transfer _ (branchAddr_rmte va el) a b v ta (branchAddr_congr va el hel a b hb) hrun

variable [IsaWitness.ModelIface.Arch.Fetch.Internal.Receipt.Lo32.Open]

private theorem ec_transport (x : Exception) (el : BitVec 2) {e s : State} (hws : ecRead e = ecRead
    s)
    {v : Int × BitVec 1} (h : QueryD (AArch64_ExceptionClass x el) e v) :
    QueryD (AArch64_ExceptionClass x el) s v := by
  obtain ⟨ta, hrun, -⟩ := h
  exact queryD_transfer _ (ec_rmte x el) e s v ta
    (ec_congr _ el e s (congrArg (fun p => p.1.EL) hws) (congrArg (fun p => p.1.nRW) hws)
      (congrArg (fun p => p.2.1) hws) (congrArg (fun p => p.2.2) hws)) hrun


private theorem lowerUsing32_ok (target : BitVec 2) (s : State) (hTarget : target ≠ EL0) (h0 :
    s.regs.PSTATE.EL = EL0)
    (hNo0 : featureAt s.regs .FEAT_AA32EL0 = false)
    (hAbove : noAArch32Above s.regs) (h64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    ∃ t, lowerUsing32 target s = .ok false t := by
  let u := (elIsInHost0 s).2
  have hu : u.regs = s.regs := elIsInHost0_regs s
  have hu0 : u.regs.PSTATE.EL = EL0 := by rw [hu, h0]
  have q0 := VectorEnable.el0Mode_run u hu0 (by rwa [hu]) (by rwa [hu])
  have huNo0 : featureAt u.regs .FEAT_AA32EL0 = false := by rw [hu, hNo0]
  simp only [VectorEnable.el0A32, huNo0, Bool.false_and] at q0
  have q1 : ELUsingAArch32 EL1 u = .ok false (elUsing EL1 u).2 := by
    rw [elUsing_run EL1 u (by decide), elUsing_false EL1 u (by rwa [hu]) (by decide)]
  have hHost : IsInHost () s = .ok (elIsInHost0 s).1 u := by
    simp only [IsInHost, bind, EStateM.bind, PreSail.readReg_apply]
    change ELIsInHost s.regs.PSTATE.EL s = _
    rw [h0, elIsInHost0_run]
  have hc : target = EL1 ∨ target = EL2 ∨ target = EL3 := by
    have hBound := target.isLt
    have hPos : target.toNat ≠ 0 := fun h => hTarget (BitVec.eq_of_toNat_eq h)
    obtain h | h | h : target.toNat = 1 ∨ target.toNat = 2 ∨ target.toNat = 3 := by omega
    · exact Or.inl (BitVec.eq_of_toNat_eq h)
    · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))
    · exact Or.inr (Or.inr (BitVec.eq_of_toNat_eq h))
  rcases hc with rfl | rfl | rfl
  · have not3 : (EL1 == EL3) = false := by decide
    have not2 : (EL1 == EL2) = false := by decide
    have sub : BitVec.subInt EL1 1 = EL0 := by decide
    cases b : (elIsInHost0 s).1 <;>
      simp [lowerUsing32, not3, not2, sub, bind, EStateM.bind, hHost, b, PreSail.readReg_apply,
        hu0, q0, pure_apply]
  · have not3 : (EL2 == EL3) = false := by decide
    have sub : BitVec.subInt EL2 1 = EL1 := by decide
    cases b : (elIsInHost0 s).1 <;>
      simp [lowerUsing32, not3, sub, bind, EStateM.bind, hHost, b, PreSail.readReg_apply,
        hu0, q0, q1, pure_apply]
  · let v := (el2Enabled s).2
    have hv : v.regs = s.regs := el2Enabled_regs s
    have noA32 : noAArch32Above v.regs := by rwa [hv]
    have run1 : ELUsingAArch32 EL1 v = .ok false (elUsing EL1 v).2 := by
      rw [elUsing_run EL1 v (by decide), elUsing_false EL1 v noA32 (by decide)]
    have run2 : ELUsingAArch32 EL2 v = .ok false (elUsing EL2 v).2 := by
      rw [elUsing_run EL2 v (by decide), elUsing_false EL2 v noA32 (by decide)]
    have en := el2Enabled_run s
    change EL2Enabled () s = .ok (el2Enabled s).1 v at en
    cases b : (el2Enabled s).1 <;>
      simp [lowerUsing32, bind, EStateM.bind, en, b, run1, run2]


theorem receipt_transport_el1_hcr
    (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) (s e t : State)
    (hEl0 : s.regs.PSTATE.EL = 0#2) (hA64 : s.regs.PSTATE.nRW = 0#1)
    (hNo32 : noAArch32Above s.regs) (hNo0 : featureAt s.regs .FEAT_AA32EL0 = false) (hNoNmi :
      featureAt s.regs .FEAT_NMI = false) (hAA64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (he : e.regs = Register.HCR_EL2.set (Sail.BitVec.updateSubrange (Register.HCR_EL2.get s.regs) 8
      8 0#1) s.regs)
    (hmem : e.mem = s.mem) (htags : e.tags = s.tags)
    (h : Iesb.Receipt Iesb.entrySub 1#2 rec ret off e t) :
    Iesb.Receipt { Iesb.entrySub with spe := Iesb.entrySub.spe ++ [.bBitVec_64 .HCR_EL2] } 1#2 rec
      ret off s t := by
  obtain ⟨q, d, hR, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have hP : e.regs.PSTATE = s.regs.PSTATE := by rw [he]; rfl
  have hF : e.regs.FeatureImpl = s.regs.FeatureImpl := by rw [he]; rfl
  have hEnc : e.regs.«__ThisInstrEnc» = s.regs.«__ThisInstrEnc» := by rw [he]; rfl
  have hws : ecRead e = ecRead s := by simp only [ecRead, hP, hF, hEnc]
  have hS1 : e.regs.bank_BitVec_64 .SCTLR_EL1 = s.regs.bank_BitVec_64 .SCTLR_EL1 := by rw [he]; rfl
  have hS2 : e.regs.bank_BitVec_64 .SCTLR_EL2 = s.regs.bank_BitVec_64 .SCTLR_EL2 := by rw [he]; rfl
  have hS3 : e.regs.bank_BitVec_64 .SCTLR_EL3 = s.regs.bank_BitVec_64 .SCTLR_EL3 := by rw [he]; rfl
  have hV1 : e.regs.bank_BitVec_64 .VBAR_EL1 = s.regs.bank_BitVec_64 .VBAR_EL1 := by rw [he]; rfl
  have hV2 : e.regs.bank_BitVec_64 .VBAR_EL2 = s.regs.bank_BitVec_64 .VBAR_EL2 := by rw [he]; rfl
  have hV3 : e.regs.bank_BitVec_64 .VBAR_EL3 = s.regs.bank_BitVec_64 .VBAR_EL3 := by rw [he]; rfl
  obtain ⟨hpsr, hbti, hpan, huao, hssbs, hmte, hgcs, hsctlr, hvbar, hnv2, hec, hpc, hnva, hlo, -,
    hnmi, hpanS⟩ := hR
  have hReadsS : q.Reads 1#2 rec off s := by
    refine ⟨savedPsr_query_congr e s hP hF hA64 hpsr,
      query_feat _ .FEAT_BTI (fun x => by unfold HaveBTIExt; exact isFeatureImplemented_run _ x) hF
        hbti,
      query_feat _ .FEAT_PAN (fun x => by unfold HavePANExt; exact isFeatureImplemented_run _ x) hF
        hpan,
      query_feat _ .FEAT_UAO (fun x => by unfold HaveUAOExt; exact isFeatureImplemented_run _ x) hF
        huao,
      query_feat _ .FEAT_SSBS (fun x => by unfold HaveSSBSExt; exact isFeatureImplemented_run _ x)
        hF hssbs,
      query_feat _ .FEAT_MTE (fun x => by unfold HaveMTEExt; exact isFeatureImplemented_run _ x) hF
        hmte,
      query_feat _ .FEAT_GCS (fun x => by unfold HaveGCS; exact isFeatureImplemented_run _ x) hF
        hgcs,
      sctlr_transport 1#2 (by decide) hS1 hS2 hS3 hsctlr,
      vbar_transport 1#2 (by decide) hV1 hV2 hV3 hvbar,
      query_feat _ .FEAT_NV2 (fun x => by unfold HaveNV2Ext; exact isFeatureImplemented_run _ x) hF
        hnv2,
      fun hrep => ec_transport _ 1#2 hws (hec hrep),
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hP] at hpc
      exact branchAddr_el1_hcr _ e s he hNo32 hAA64 hpc
    · -- nvAdjCond 1#2 at EL0 returns false directly
      obtain ⟨ta, hta, -⟩ := hnva
      have evalNva : ∀ x : State, x.regs.PSTATE.EL = 0#2 → nvAdjCond 1#2 x = .ok false x := by
        intro x hx
        unfold nvAdjCond
        have rP : readReg Register.PSTATE x = .ok x.regs.PSTATE x := rfl
        simp only [bind, EStateM.bind, rP, hx, show (0#2 == EL1) = false from rfl,
          Bool.false_and, Bool.false_eq_true, ite_false, pure, EStateM.pure]
      rw [evalNva e ((congrArg ProcState.EL hP).trans hEl0)] at hta
      have hqF := (EStateM.Result.ok.inj hta).1
      exact ⟨s, by rw [evalNva s hEl0, hqF], rfl, rfl, rfl, rfl⟩
    · -- lowerUsing32 1#2 at EL0 runs ELUsingAArch32 0#2 (which is false at nRW = 0#1)
      intro _
      obtain ⟨ta, hta, -⟩ := hlo (by rw [hP, hEl0]; decide)
      obtain ⟨te', hle⟩ := lowerUsing32_ok 1#2 e (by decide) ((congrArg ProcState.EL hP).trans hEl0)
        (by unfold featureAt; rw [hF]; exact hNo0)
        (by unfold noAArch32Above at hNo32 ⊢; simp only [featureAt, hF]; exact hNo32)
        (by unfold featureAt; rw [hF]; exact hAA64)
      obtain ⟨ts', hls⟩ := lowerUsing32_ok 1#2 s (by decide) hEl0 hNo0 hNo32 hAA64
      rw [hle] at hta
      have hqF := (EStateM.Result.ok.inj hta).1
      rw [hqF] at hls
      have hrm := lo32_rmte 1#2 s
      rw [hls] at hrm
      exact ⟨ts', hls, congrArg (·.1) hrm, congrArg (·.2.1) hrm, congrArg (·.2.2.1) hrm, congrArg
        (·.2.2.2) hrm⟩
    · -- GetCurrentEXLOCKEN: vacuous at EL0 (0#2 ≠ 1#2)
      intro _ hEL
      rw [hEl0] at hEL; cases hEL
    · -- nmiCond 1#2 with FEAT_NMI = false returns false
      obtain ⟨ta, hta, -⟩ := hnmi
      have evalNmi : ∀ x : State, featureAt x.regs .FEAT_NMI = false → nmiCond 1#2 x = .ok false x
        := by
        intro x hN
        have hQ : HaveFeatNMI () x = .ok false x := by
          unfold HaveFeatNMI
          have h := isFeatureImplemented_query .FEAT_NMI x
          rwa [hN] at h
        unfold nmiCond
        simp only [bind, EStateM.bind, hQ, Bool.false_eq_true, ite_false, pure, EStateM.pure]
      rw [evalNmi (entryView 1#2 e) (by unfold featureAt entryView; rw [hF]; exact hNoNmi)] at hta
      have hqF := (EStateM.Result.ok.inj hta).1
      exact ⟨entryView 1#2 s, by rw [evalNmi (entryView 1#2 s) (by unfold featureAt entryView; exact
        hNoNmi), hqF],
        rfl, rfl, rfl, rfl⟩
    · -- panCond at entryView 1#2 (EL = 1#2) reads FEAT_PAN and SCTLR_EL1 only
      obtain ⟨ta, hta, -⟩ := hpanS
      have evalPan : ∀ x : State, x.regs.PSTATE.EL = 1#2 →
          ∃ t', panCond x = .ok (featureAt x.regs .FEAT_PAN &&
            (_get_SCTLRType_SPAN (x.regs.bank_BitVec_64 .SCTLR_EL1) == 0#1)) t' ∧
            t'.regs = x.regs := by
        intro x hEL
        have hQ : HavePANExt () x = .ok (featureAt x.regs .FEAT_PAN) x := by
          unfold HavePANExt; exact isFeatureImplemented_query .FEAT_PAN x
        have hP' : readReg Register.PSTATE x = .ok x.regs.PSTATE x := rfl
        unfold panCond
        cases hPF : featureAt x.regs .FEAT_PAN
        · rw [hPF] at hQ
          refine ⟨x, ?_, rfl⟩
          simp only [bind, EStateM.bind, hQ, Bool.false_eq_true, ite_false, Bool.false_and, pure,
            EStateM.pure]
        · rw [hPF] at hQ
          have hSctlr : SCTLR_read__1 () x = .ok (x.regs.bank_BitVec_64 .SCTLR_EL1) (bumpState 667
            x) := by
            unfold SCTLR_read__1 S1TranslationRegime__1
            have hR1 := sctlr_entry_run 1#2 x (by decide)
            simp only [bind, EStateM.bind, hP', hEL, s1tr_ne0 1#2 (by decide), pure, EStateM.pure,
              hR1, entrySctlr, EL1, ite_true]; rfl
          refine ⟨bumpState 667 x, ?_, rfl⟩
          simp only [bind, EStateM.bind, hQ, ite_true, hP', hEL, show (1#2 == EL1) = true from rfl,
            hSctlr, Bool.true_and, pure, EStateM.pure]
      obtain ⟨te', hpe, _⟩ := evalPan (entryView 1#2 e) rfl
      obtain ⟨ts', hps, _⟩ := evalPan (entryView 1#2 s) rfl
      rw [hpe] at hta
      have hv := (EStateM.Result.ok.inj hta).1
      have hEqP : (featureAt (entryView 1#2 e).regs .FEAT_PAN &&
          (_get_SCTLRType_SPAN ((entryView 1#2 e).regs.bank_BitVec_64 .SCTLR_EL1) == 0#1)) =
          (featureAt (entryView 1#2 s).regs .FEAT_PAN &&
          (_get_SCTLRType_SPAN ((entryView 1#2 s).regs.bank_BitVec_64 .SCTLR_EL1) == 0#1)) := by
        simp only [entryView, featureAt, hF, hS1]
      rw [← hEqP, hv] at hps
      have hrm := pan_rmte (entryView 1#2 s)
      rw [hps] at hrm
      have h1 := congrArg (fun p => p.1) hrm
      have h2 := congrArg (fun p => p.2.1) hrm
      have h3 := congrArg (fun p => p.2.2.1) hrm
      have h4 := congrArg (fun p => p.2.2.2) hrm
      exact ⟨ts', hps, h1, h2, h3, h4⟩
  have hDisj : (entryFootprint 1#2 (entrySub.sve ++ entrySub.brbe ++ (entrySub.spe ++ [.bBitVec_64
    .HCR_EL2]))).Pairwise Disj := by
    unfold Disj; decide
  have hNodup : (entryFootprint 1#2 (entrySub.sve ++ entrySub.brbe ++ (entrySub.spe ++ [.bBitVec_64
    .HCR_EL2]))).Nodup := by
    decide
  have hHcrRestore : Footprint.restore [.bBitVec_64 .HCR_EL2] s.regs e.regs = s.regs := by
    rw [he]
    simp only [Footprint.restore, List.foldl, Loc.copy, Register.HCR_EL2, Regs.ref_BitVec_64,
      RegMap.set]
    cases s.regs; simp only [Regs.mk.injEq, and_self, true_and, and_true]; funext k
    by_cases hk : k = .HCR_EL2
    · subst hk; simp
    · simp [hk]
  refine ⟨q, d, hReadsS, h1, h2, ?_, h4, h5, ?_, h7.trans hmem, h8.trans htags⟩
  · rw [h3, hP]
  · exact restore_compose_gen [.bBitVec_64 .HCR_EL2] 1#2 hDisj hNodup s.regs e.regs t.regs
      hHcrRestore h6


theorem receipt_transport_same (el : BitVec 2) (hel : el ≠ 0#2) (rec : ExceptionRecord)
    (ret : BitVec 64) (off : Int) (s e t : State) (ha64 : s.regs.PSTATE.nRW = 0#1)
    (hsame : Drive.Same s e) (hRec : Iesb.Receipt Iesb.entrySub el rec ret off e t) :
    Iesb.Receipt { Iesb.entrySub with spe := Iesb.entrySub.spe ++ [.bBitVec_64 .HCR_EL2] }
      el rec ret off s t := by
  have h0 := receipt_transport [] (List.nil_sublist _) el rec ret off hel s e t ha64
    (by simp [Footprint.restore, hsame.1]) hsame.2.1 hsame.2.2.1 hRec
  have hDisj : (entryFootprint el (entrySub.sve ++ entrySub.brbe ++
      (entrySub.spe ++ [.bBitVec_64 .HCR_EL2]))).Pairwise Disj := by
    have hc : el = 1#2 ∨ el = 2#2 ∨ el = 3#2 := by
      exact (show ∀ e : BitVec 2, e ≠ 0#2 → e = 1#2 ∨ e = 2#2 ∨ e = 3#2 by decide) el hel
    unfold Disj; rcases hc with rfl | rfl | rfl <;> decide
  exact receipt_mono [] [.bBitVec_64 .HCR_EL2] (List.nil_sublist _)
    (List.nil_subset _) el rec ret off hel s t hDisj h0

theorem reads_transport_same (q : EntryQ) (el : BitVec 2) (rec : ExceptionRecord) (off : Int)
    (hel : el ≠ 0#2) (s0 s : State) (ha64 : s.regs.PSTATE.nRW = 0#1) (hregs : s0.regs = s.regs)
    (hR : q.Reads el rec off s0) : q.Reads el rec off s :=
  reads_transport_agree q el rec off hel s s0 ha64
    (fun l _ => by rw [hregs]; exact copy_self l s.regs) hR


end IsaWitness.ModelIface.Arch.S3Interrupt
end
