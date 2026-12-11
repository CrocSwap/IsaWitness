/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Defs
public import IsaWitness.Std.Cycle.Outcome
public import IsaWitness.Std.Cycle.Proof.S3Interrupt
public import IsaWitness.Std.Cycle.Kit.Receipt.Internal.Transport
public import IsaWitness.Std.UserView.Entry.Internal.CycleInterruptNoME
import all IsaWitness.Std.Cycle.Kit.Receipt.Internal.Transport
import all IsaWitness.Std.Cycle.Proof.S3Interrupt
import all IsaWitness.Std.UserView.Entry.Internal.CycleInterruptNoME
import all IsaWitness.Std.Arch.Exception.Internal.Entry
import all IsaWitness.Std.Arch.Exception.Internal.EntryInterruptRoutes
import all IsaWitness.Std.Arch.Exception.Internal.BranchAddrCongr
import all IsaWitness.Std.Arch.Exception.Internal.EntryReadRuns
import all IsaWitness.Std.Arch.Translate.Internal.Run

/-!
# S3 Transported `PartInterrupt` (`TakePendingInterrupts` from `s` to `t`)

Transports all 6 arms of `TakePendingInterrupts` directly from the cycle-start state `s` to the
final state `t` using `modsys`'s `ReceiptTransport`:
- Quiet arm: `TakePendingInterrupts req s = .ok false t ∧ Drive.Same s t`.
- Physical/virtual IRQ & FIQ arms: transported across `Drive.Same s entry` via `receipt_transport []`
  and widened to `[.bBitVec_64 .HCR_EL2]` via `receipt_mono`.
- Virtual SError arm: transported across `HCR_EL2.VSE := 0` (preserving `mem` and `tags`) with
  `extra = [.bBitVec_64 .HCR_EL2]`, proving all 17 `EntryQ.Reads` conjuncts at `el = 1#2` from
  `EL0` are independent of `HCR_EL2`.
-/

public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Exception.Iesb
open IsaWitness.Std.Regime IsaWitness.Std.Translate.Proof
open IsaWitness.Std.UserView.LocAlg

namespace IsaWitness.Std.Cycle.Proof

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

/-- `virtualSErrorCut` preserving `mem` and `tags` in addition to `afterVirtualSError`. -/
private theorem virtualSErrorCut_mem (s : State) (el0 : s.regs.PSTATE.EL = EL0)
    (no32 : noAArch32Above s.regs) (ras : featureAt s.regs .FEAT_RAS = true)
    (enabled : (el2Enabled s).1 = true)
    (tge : _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s.regs) = 0#1)
    (routed : _get_HCR_EL2_Type_AMO (Register.HCR_EL2.get s.regs) = 1#1) :
    ∃ (entry : State) (rec : ExceptionRecord),
      entry.regs = Register.HCR_EL2.set (Sail.BitVec.updateSubrange (Register.HCR_EL2.get s.regs) 8 8 0#1) s.regs ∧
      entry.mem = s.mem ∧ entry.tags = s.tags ∧
      ∀ next : BitVec 2 → ExceptionRecord → BitVec 64 → Int → SailM Unit,
        virtualSErrorRoute next () s = next EL1 rec s.regs._PC 0x180 entry := by
  obtain ⟨_, drawn, hDraw, ds, dm, dt, _⟩ := Drive.keeps_occ_draw 2420
    (fun l => (undefined_bool_at l () : SailM Bool)) (fun _ t => ⟨_, rfl⟩) s
  simp only [bind, EStateM.bind] at hDraw
  let u := (el2Enabled drawn).2
  have en : EL2Enabled () drawn = .ok true u := by
    rw [el2Enabled_run, el2Enabled_congr s drawn ds no32.2.2, enabled]
  have us : u.regs = s.regs := (Regime.el2Enabled_regs drawn).trans ds
  have uf := el2Enabled_frame drawn
  have um : u.mem = s.mem := uf.2.1.trans dm
  have ut : u.tags = s.tags := uf.2.2.2.2.2.2.trans dt
  have pc := thisInstrAddr_run u
  rw [us] at pc
  obtain ⟨rec, ⟨made, hRec, mr, mm, mt, _⟩, _, _⟩ := excSyndrome_keeps .Exception_SError u
  have ms := mr.trans us
  have queryRas : HaveRASExt () made = .ok true made := by
    unfold HaveRASExt
    exact (show featureAt made.regs .FEAT_RAS = true by rwa [ms]) ▸ isFeatureImplemented_query .FEAT_RAS made
  let vse := Register.VSESR_EL2.get s.regs
  let rec' := { rec with syndrome := (Sail.BitVec.updateSubrange
    (BitVec.update rec.syndrome 24 (Bit (_get_VSESR_EL2_Type_IDS vse))) 23 0 (_get_VSESR_EL2_Type_ISS vse)) }
  have rV : readReg Register.VSESR_EL2 made = .ok vse made := by
    rw [show vse = Register.VSESR_EL2.get made.regs by rw [ms]]; rfl
  let atClear := (elUsing EL2 made).2
  have hEl : ELUsingAArch32 EL2 made = .ok false atClear := by
    rw [elUsing_run _ _ (by decide), elUsing_false _ _ (ms ▸ no32) (by decide)]
  have cs : atClear.regs = s.regs := (elUsing_regs EL2 made).trans ms
  have hElFrame := elUsing_frame EL2 made
  have cm : atClear.mem = s.mem := hElFrame.2.1.trans (mm.trans um)
  have ct : atClear.tags = s.tags := hElFrame.2.2.2.2.2.2.trans (mt.trans ut)
  let entry : State :=
    { atClear with regs := Register.HCR_EL2.set (Sail.BitVec.updateSubrange (Register.HCR_EL2.get s.regs) 8 8 0#1) s.regs }
  have rC : readReg Register.HCR_EL2 atClear = .ok (Register.HCR_EL2.get s.regs) atClear := by
    rw [← cs]; rfl
  have write : writeReg Register.HCR_EL2 (Sail.BitVec.updateSubrange (Register.HCR_EL2.get s.regs) 8 8 0#1) atClear =
      .ok () entry := by unfold entry; rw [← cs]; rfl
  have cleared : ClearPendingVirtualSError () made = .ok () entry := by
    simp only [ClearPendingVirtualSError, bind, EStateM.bind, hEl, Bool.false_eq_true, ite_false, rC, write]
  refine ⟨entry, rec', rfl, cm, ct, ?_⟩
  intro next
  have rP : readReg Register.PSTATE drawn = .ok s.regs.PSTATE drawn := by rw [← ds]; rfl
  have rH : readReg Register.HCR_EL2 u = .ok (Register.HCR_EL2.get s.regs) u := by rw [← us]; rfl
  have assertOk (msg : String) : (ArmFull.assert true msg : SailM Unit) u = .ok () u := rfl
  simp only [virtualSErrorRoute, bind, EStateM.bind, hDraw, rP, el0, beq_self_eq_true, ite_true, en,
    assertOk, rH, tge, routed, pc, hRec, queryRas, rV, pure_apply, cleared]
  rfl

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

/-- At `el = 1#2`, `EffectiveTBI va true 1#2` reads only `FeatureImpl` and `TCR_EL1` (independent of `HCR_EL2`). -/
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
    simp only [Bool.false_eq_true, ite_false, ite_true, hTcr, hPac, bind, EStateM.bind, pure, EStateM.pure,
      Bool.not_false, Bool.not_true, Bool.true_or, Bool.false_or, Bool.or_false, Bool.and_true, Bool.and_false] <;>
    cases (_get_TCR_EL1_Type_TBI1 (Register.TCR_EL1.get s.regs) == 1#1) <;>
    cases (_get_TCR_EL1_Type_TBI0 (Register.TCR_EL1.get s.regs) == 1#1) <;>
    (try simp only [Bool.false_eq_true, ite_false, ite_true, hPac, bind, EStateM.bind, pure, EStateM.pure,
      Bool.not_false, Bool.not_true, Bool.true_or, Bool.false_or, Bool.or_false, Bool.and_true, Bool.and_false]) <;>
    rfl

/-- At `el = 1#2` from `EL0`, `AArch64_BranchAddr va 1#2` is independent of `HCR_EL2`. -/
private theorem branchAddr_el1_hcr (va : BitVec 64) (e s : State)
    (he : e.regs = Register.HCR_EL2.set (Sail.BitVec.updateSubrange (Register.HCR_EL2.get s.regs) 8 8 0#1) s.regs)
    (hNo32 : noAArch32Above s.regs) (hAA64 : featureAt s.regs .FEAT_AA64EL0 = true)
    {v : BitVec 64} (h : QueryD (AArch64_BranchAddr va 1#2) (entryView 1#2 e) v) :
    QueryD (AArch64_BranchAddr va 1#2) (entryView 1#2 s) v := by
  have evalAt : ∀ (x : State), x.regs.PSTATE.EL = 1#2 → x.regs.PSTATE.nRW = 0#1 → noAArch32Above x.regs → featureAt x.regs .FEAT_AA64EL0 = true →
      ∃ t, AArch64_BranchAddr va 1#2 x = .ok (branchAddrEl1Val va x.regs) t ∧ t.regs = x.regs := by
    intro x hEL hRW hN32 h64
    have hU32 : UsingAArch32 () x = .ok false x := usingAArch32_false x hRW (by simp [haveAArch64, h64])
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
    have hAddrTop : AddrTop va true 1#2 x = .ok (if (effTbiEl1Val va x.regs == 1#1) = true then (55 : Int) else 63) x2 := by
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
  obtain ⟨te, hre, _⟩ := evalAt (entryView 1#2 e) rfl rfl hNo32E (by simp only [entryView, he, featureAt]; exact hAA64)
  obtain ⟨ts, hrs, _⟩ := evalAt (entryView 1#2 s) rfl rfl hNo32S (by simp only [entryView, featureAt]; exact hAA64)
  obtain ⟨ta, hta, _⟩ := h
  rw [hre] at hta
  have hv := (EStateM.Result.ok.inj hta).1
  have hEqVal : branchAddrEl1Val va (entryView 1#2 e).regs = branchAddrEl1Val va (entryView 1#2 s).regs := by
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
private theorem receipt_transport_el1_hcr
    (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) (s e t : State)
    (hEl0 : s.regs.PSTATE.EL = 0#2) (hA64 : s.regs.PSTATE.nRW = 0#1)
    (hNo32 : noAArch32Above s.regs) (hNo0 : featureAt s.regs .FEAT_AA32EL0 = false) (hNoNmi : featureAt s.regs .FEAT_NMI = false) (hAA64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (he : e.regs = Register.HCR_EL2.set (Sail.BitVec.updateSubrange (Register.HCR_EL2.get s.regs) 8 8 0#1) s.regs)
    (hmem : e.mem = s.mem) (htags : e.tags = s.tags)
    (h : Iesb.Receipt Iesb.entrySub 1#2 rec ret off e t) :
    Iesb.Receipt { Iesb.entrySub with spe := Iesb.entrySub.spe ++ [.bBitVec_64 .HCR_EL2] } 1#2 rec ret off s t := by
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
  obtain ⟨hpsr, hbti, hpan, huao, hssbs, hmte, hgcs, hsctlr, hvbar, hnv2, hec, hpc, hnva, hlo, -, hnmi, hpanS⟩ := hR
  have hReadsS : q.Reads 1#2 rec off s := by
    refine ⟨savedPsr_query_congr e s hP hF hA64 hpsr,
      query_feat _ .FEAT_BTI (fun x => by unfold HaveBTIExt; exact isFeatureImplemented_run _ x) hF hbti,
      query_feat _ .FEAT_PAN (fun x => by unfold HavePANExt; exact isFeatureImplemented_run _ x) hF hpan,
      query_feat _ .FEAT_UAO (fun x => by unfold HaveUAOExt; exact isFeatureImplemented_run _ x) hF huao,
      query_feat _ .FEAT_SSBS (fun x => by unfold HaveSSBSExt; exact isFeatureImplemented_run _ x) hF hssbs,
      query_feat _ .FEAT_MTE (fun x => by unfold HaveMTEExt; exact isFeatureImplemented_run _ x) hF hmte,
      query_feat _ .FEAT_GCS (fun x => by unfold HaveGCS; exact isFeatureImplemented_run _ x) hF hgcs,
      sctlr_transport 1#2 (by decide) hS1 hS2 hS3 hsctlr,
      vbar_transport 1#2 (by decide) hV1 hV2 hV3 hvbar,
      query_feat _ .FEAT_NV2 (fun x => by unfold HaveNV2Ext; exact isFeatureImplemented_run _ x) hF hnv2,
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
      exact ⟨ts', hls, congrArg (·.1) hrm, congrArg (·.2.1) hrm, congrArg (·.2.2.1) hrm, congrArg (·.2.2.2) hrm⟩
    · -- GetCurrentEXLOCKEN: vacuous at EL0 (0#2 ≠ 1#2)
      intro _ hEL
      rw [hEl0] at hEL; cases hEL
    · -- nmiCond 1#2 with FEAT_NMI = false returns false
      obtain ⟨ta, hta, -⟩ := hnmi
      have evalNmi : ∀ x : State, featureAt x.regs .FEAT_NMI = false → nmiCond 1#2 x = .ok false x := by
        intro x hN
        have hQ : HaveFeatNMI () x = .ok false x := by
          unfold HaveFeatNMI
          have h := isFeatureImplemented_query .FEAT_NMI x
          rwa [hN] at h
        unfold nmiCond
        simp only [bind, EStateM.bind, hQ, Bool.false_eq_true, ite_false, pure, EStateM.pure]
      rw [evalNmi (entryView 1#2 e) (by unfold featureAt entryView; rw [hF]; exact hNoNmi)] at hta
      have hqF := (EStateM.Result.ok.inj hta).1
      exact ⟨entryView 1#2 s, by rw [evalNmi (entryView 1#2 s) (by unfold featureAt entryView; exact hNoNmi), hqF],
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
          simp only [bind, EStateM.bind, hQ, Bool.false_eq_true, ite_false, Bool.false_and, pure, EStateM.pure]
        · rw [hPF] at hQ
          have hSctlr : SCTLR_read__1 () x = .ok (x.regs.bank_BitVec_64 .SCTLR_EL1) (bumpState 667 x) := by
            unfold SCTLR_read__1 S1TranslationRegime__1
            have hR1 := sctlr_entry_run 1#2 x (by decide)
            simp only [bind, EStateM.bind, hP', hEL, s1tr_ne0 1#2 (by decide), pure, EStateM.pure, hR1, entrySctlr, EL1, ite_true]; rfl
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
  have hDisj : (entryFootprint 1#2 (entrySub.sve ++ entrySub.brbe ++ (entrySub.spe ++ [.bBitVec_64 .HCR_EL2]))).Pairwise Disj := by
    unfold Disj; decide
  have hNodup : (entryFootprint 1#2 (entrySub.sve ++ entrySub.brbe ++ (entrySub.spe ++ [.bBitVec_64 .HCR_EL2]))).Nodup := by
    decide
  have hHcrRestore : Footprint.restore [.bBitVec_64 .HCR_EL2] s.regs e.regs = s.regs := by
    rw [he]
    simp only [Footprint.restore, List.foldl, Loc.copy, Register.HCR_EL2, Regs.ref_BitVec_64, RegMap.set]
    cases s.regs; simp only [Regs.mk.injEq, and_self, true_and, and_true]; funext k
    by_cases hk : k = .HCR_EL2
    · subst hk; simp
    · simp [hk]
  refine ⟨q, d, hReadsS, h1, h2, ?_, h4, h5, ?_, h7.trans hmem, h8.trans htags⟩
  · rw [h3, hP]
  · exact restore_compose_gen [.bBitVec_64 .HCR_EL2] 1#2 hDisj hNodup s.regs e.regs t.regs hHcrRestore h6

/-- **Complete transported `PartInterrupt` outcome from cycle-start `s` to `t`:**
either `TakePendingInterrupts req s = .ok false t` with `Drive.Same s t`, or an architectural
interrupt (`.irq`, `.fiq`, or `.serror`) is taken with target `el ∈ {1#2, 2#2, 3#2}`, an S6
`Iesb.Receipt` directly from `s` to `t` with footprint extension `[.bBitVec_64 .HCR_EL2]`,
`reportsFar rec.exceptype = false`, and preserved `_EDSCR` status. -/
theorem takePendingInterrupts_transported (s : State) (req : InterruptReq)
    (hExec : CycleExecReady s)
    (hInt : CycleInterruptEntryConfig s.regs)
    (hEdscr : (Register._EDSCR.get s.regs).extractLsb' 0 6 ∈ ([1#6, 2#6] : List (BitVec 6))) :
    (∃ t, TakePendingInterrupts req s = .ok false t ∧ Drive.Same s t) ∨
    (∃ (t : State) (el : BitVec 2) (rec : ExceptionRecord) (off : Int) (cls : ExceptionClass),
      TakePendingInterrupts req s = .error (.User (.Error_ExceptionTaken ())) t ∧
      (cls = .irq ∨ cls = .fiq ∨ cls = .serror) ∧
      cls = ExceptionClass.ofException rec.exceptype ∧
      (el = 1#2 ∨ el = 2#2 ∨ el = 3#2) ∧
      t.regs.PSTATE.EL = el ∧
      Iesb.Receipt { Iesb.entrySub with spe := Iesb.entrySub.spe ++ [.bBitVec_64 .HCR_EL2] }
        el rec s.regs._PC off s t ∧
      Exception.reportsFar rec.exceptype = false ∧
      (Register._EDSCR.get t.regs).extractLsb' 0 6 ∈ ([1#6, 2#6] : List (BitVec 6))) := by
  obtain ⟨step, _⟩ := (cycleExecReady_iff s).1 hExec
  obtain ⟨entryConfig, noNmi, noTme, ras⟩ := hInt
  have noRme : featureAt s.regs .FEAT_RME = false := entryConfig.2.2.2.2.1
  obtain ⟨action, before, arm, same, result⟩ :=
    guardedInterruptHook s req step.user noNmi noTme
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
  have transportSame {el : BitVec 2} (hel : el ≠ 0#2) {rec : ExceptionRecord} {off : Int}
      {entry t : State} (hSameE : Drive.Same s entry)
      (hRec : Iesb.Receipt Iesb.entrySub el rec s.regs._PC off entry t) :
      Iesb.Receipt { Iesb.entrySub with spe := Iesb.entrySub.spe ++ [.bBitVec_64 .HCR_EL2] }
        el rec s.regs._PC off s t := by
    have h0 := receipt_transport [] (List.nil_sublist _) el rec s.regs._PC off hel s entry t
      step.user.aarch64 hSameE.1 hSameE.2.1 hSameE.2.2.1 hRec
    have hDisj : (entryFootprint el (entrySub.sve ++ entrySub.brbe ++ (entrySub.spe ++ [.bBitVec_64 .HCR_EL2]))).Pairwise Disj := by
      unfold Disj; rcases el_cases el hel with rfl | rfl | rfl <;> decide
    exact receipt_mono [] [.bBitVec_64 .HCR_EL2] (List.nil_sublist _) (List.nil_subset _) el rec s.regs._PC off hel s t hDisj h0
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
    exact Or.inr ⟨t, el, rec, 0x80, .irq, hTaken, .inl rfl, by rw [hKind]; rfl,
      el_cases el target.1, hElT, transportSame target.1 hSameE hRec, by rw [hKind]; rfl, hEdscrT⟩
  | physicalFiq =>
    obtain ⟨entry, el, rec, frame, target, route⟩ := physicalFIQCut before user.el0 user.noAArch32Above.2.2
    have hSameE : Drive.Same s entry := same_trans' same frame
    have hCtx := plainCtx frame target
    obtain ⟨t, hTaken, hKind, hElT, hRec, hEdscrT⟩ :=
      selectedInterrupt_receipt s before entry req .Exception_FIQ false el rec 0x100 (.inr (.inl rfl))
        beforeCfg user.el0 same result route hCtx (plainQuiet frame) (by rw [hSameE.1]; exact hEdscr)
    exact Or.inr ⟨t, el, rec, 0x100, .fiq, hTaken, .inr (.inl rfl), by rw [hKind]; rfl,
      el_cases el target.1, hElT, transportSame target.1 hSameE hRec, by rw [hKind]; rfl, hEdscrT⟩
  | virtualIrq enabled =>
    obtain ⟨e2, tge, routed⟩ := guard enabled
    obtain ⟨entry, rec, frame, route⟩ := virtualIRQCut before user.el0 e2 tge routed
    have hSameE : Drive.Same s entry := same_trans' same frame
    have hCtx := plainCtx frame (firstLevel entry)
    obtain ⟨t, hTaken, hKind, hElT, hRec, hEdscrT⟩ :=
      selectedInterrupt_receipt s before entry req .Exception_IRQ true EL1 rec 0x80 (.inl rfl)
        beforeCfg user.el0 same result route hCtx (plainQuiet frame) (by rw [hSameE.1]; exact hEdscr)
    exact Or.inr ⟨t, EL1, rec, 0x80, .irq, hTaken, .inl rfl, by rw [hKind]; rfl,
      .inl rfl, hElT, transportSame (by decide) hSameE hRec, by rw [hKind]; rfl, hEdscrT⟩
  | virtualFiq enabled =>
    obtain ⟨e2, tge, routed⟩ := guard enabled
    obtain ⟨entry, rec, frame, route⟩ := virtualFIQCut before user.el0 e2 tge routed
    have hSameE : Drive.Same s entry := same_trans' same frame
    have hCtx := plainCtx frame (firstLevel entry)
    obtain ⟨t, hTaken, hKind, hElT, hRec, hEdscrT⟩ :=
      selectedInterrupt_receipt s before entry req .Exception_FIQ true EL1 rec 0x100 (.inr (.inl rfl))
        beforeCfg user.el0 same result route hCtx (plainQuiet frame) (by rw [hSameE.1]; exact hEdscr)
    exact Or.inr ⟨t, EL1, rec, 0x100, .fiq, hTaken, .inr (.inl rfl), by rw [hKind]; rfl,
      .inl rfl, hElT, transportSame (by decide) hSameE hRec, by rw [hKind]; rfl, hEdscrT⟩
  | virtualSError enabled =>
    obtain ⟨e2, tge, routed⟩ := guard enabled
    obtain ⟨entry, rec, regs, hMemB, hTagsB, route⟩ :=
      virtualSErrorCut_mem before user.el0 user.noAArch32Above (same.1 ▸ ras) e2 tge routed
    have hRegsS : entry.regs =
        Register.HCR_EL2.set (Sail.BitVec.updateSubrange (Register.HCR_EL2.get s.regs) 8 8 0#1) s.regs := by
      rw [regs, same.1]
    have hMemS : entry.mem = s.mem := hMemB.trans same.2.1
    have hTagsS : entry.tags = s.tags := hTagsB.trans same.2.2.1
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
    have hRecS := receipt_transport_el1_hcr rec s.regs._PC 0x180 s entry t
      step.user.el0 step.user.aarch64 step.user.noAArch32Above entryConfig.2.1 noNmi step.user.aa64el0
      hRegsS hMemS hTagsS hRec
    exact Or.inr ⟨t, EL1, rec, 0x180, .serror, hTaken, .inr (.inr rfl), by rw [hKind]; rfl,
      .inl rfl, hElT, hRecS, by rw [hKind]; rfl, hEdscrT⟩

/-- Non-vacuous satisfiability witness for `takePendingInterrupts_transported`. -/
theorem s3_interruptTransport_sat :
    ∃ (s : State) (_req : InterruptReq),
      CycleExecReady s ∧
      CycleInterruptEntryConfig s.regs ∧
      (Register._EDSCR.get s.regs).extractLsb' 0 6 ∈ ([1#6, 2#6] : List (BitVec 6)) :=
  s3_interrupt_sat


end IsaWitness.Std.Cycle.Proof
end
