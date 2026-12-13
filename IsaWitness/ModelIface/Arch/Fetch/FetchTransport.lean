/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Internal.L2.Pre
public import IsaWitness.ModelIface.Arch.Translate.Internal.L2.TopFrame
public import IsaWitness.ModelIface.Arch.Translate.Internal.Frames
public import IsaWitness.ModelIface.Arch.Fetch.FetchControl
public import IsaWitness.ModelIface.Arch.Translate.Internal.WpDet

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]

-- CORE: recover and transport the selected configuration from its model query observations.
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

set_option linter.unusedSectionVars false

namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Mem IsaWitness.Std.Regime

theorem cfgAt_of_facts {s : State} {va : BitVec 64} {c : Cfg} {wp : S1TTWParams}
    (facts : CfgFacts s va c wp) : cfgAt s va = some c := by
  obtain ⟨el2, hel2, noS2⟩ := facts.el2
  obtain ⟨tg, decode, hasTG⟩ := facts.tg
  obtain ⟨mn, mx, hmin, hmax, low, high⟩ := facts.txsz
  obtain ⟨ep, hep, hEpd⟩ := facts.epd
  obtain ⟨tt, htt, hTtbr⟩ := facts.ttbr
  obtain ⟨pm, hpm, hPamax⟩ := facts.pamax
  obtain ⟨oa, hoa, hOa⟩ := facts.oa
  have limit : decide (mn ≤ (wp.txsz.toNat : Int) ∧ (wp.txsz.toNat : Int) ≤ mx) = true :=
    decide_eq_true ⟨low, high⟩
  unfold cfgAt
  simp only [Option.bind_eq_bind, facts.regime, facts.v1, facts.s1, hel2, noS2,
    facts.tlb, facts.rme, facts.wpRun, facts.zero, need, Bool.not_false, Option.bind_some, ite_true]
  unfold tgDecode at decode
  by_cases range : va.getLsbD 55 = true <;>
    simp only [range, Bool.false_eq_true, ite_true, ite_false] at decode ⊢
  all_goals
    simp only [decode, hasTG, facts.poe.1, facts.poe.2, hmin, hmax, limit, facts.mair,
      hep, htt, facts.lpa, hpm, hoa, facts.dc, facts.ic, facts.contig, facts.nT,
      Bool.not_false, Bool.true_and, Option.bind_some, ite_true, Option.pure_def, Option.some.injEq]
  all_goals rw [← facts.tgx, ← facts.txszEq, ← facts.tbi, ← facts.tbid, ← hEpd, ← facts.e0pd,
    ← facts.hpd, ← facts.ha, ← facts.hd, ← facts.wxn, ← facts.ee, ← hOa, ← facts.ps52,
    ← hPamax, ← facts.mairEq, ← hTtbr]

theorem runVal_same_regs {α : Type} {q : SailM α} {s t : State}
    (det : DetH q q s Eq) (regs : t.regs = s.regs) : runVal q t = runVal q s := by
  rcases det t s regs rfl with ⟨a, u, b, v, p, q, _, _, rfl⟩ | ⟨_, _, _, _, p, q⟩ <;>
    simp only [runVal, p, q]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 100000 in
theorem poeDet (r : Regime) (nv : BitVec 1) (s : State) (h : isV1Regime r = true) :
    DetH (AArch64_S1E0POEnabled r nv) (AArch64_S1E0POEnabled r nv) s Eq := by
  cases r <;> simp only [isV1Regime, Bool.false_eq_true]
      at h <;> (unfold AArch64_S1E0POEnabled; det_tac)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 100000 in
theorem ttbrDet (r : Regime) (va : BitVec 64) (s : State) (h : isV1Regime r = true) :
    DetH (AArch64_S1TTBR r va) (AArch64_S1TTBR r va) s Eq := by
  cases r <;> simp only [isV1Regime, Bool.false_eq_true] at h <;> (unfold AArch64_S1TTBR; det_tac)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 100000 in
theorem icacheDet (r : Regime) (s : State) (h : isV1Regime r = true) :
    DetH (AArch64_S1ICacheEnabled r) (AArch64_S1ICacheEnabled r) s Eq := by
  cases r <;> simp only [isV1Regime, Bool.false_eq_true]
      at h <;> (unfold AArch64_S1ICacheEnabled; det_tac)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 100000 in
theorem lpaDet (s : State) :
    DetH (Have52BitPAExt ()) (Have52BitPAExt ()) s Eq := by
  unfold Have52BitPAExt
  det_tac

set_option maxHeartbeats 800000 in
set_option maxRecDepth 100000 in
theorem paMaxDet (s : State) :
    DetH (AArch64_PAMax ()) (AArch64_PAMax ()) s Eq := by
  unfold AArch64_PAMax
  det_tac

set_option maxHeartbeats 800000 in
set_option maxRecDepth 100000 in
theorem addressSizeDet (s : State) (size : BitVec 1) (ps : BitVec 3) (tg : TGx) :
    DetH (AArch64_PhysicalAddressSize size ps tg) (AArch64_PhysicalAddressSize size ps tg) s Eq :=
        by
  cases tg <;> (unfold AArch64_PhysicalAddressSize; det_tac)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 100000 in
theorem contiguousDet (s : State) :
    DetH (__IMPDEF_boolean "Translation fault on misprogrammed contiguous bit") (__IMPDEF_boolean
        "Translation fault on misprogrammed contiguous bit") s Eq := by
  apply DetH.regsVal
  exact fun t t' _ => ⟨false, rfl, rfl⟩

set_option maxHeartbeats 800000 in
set_option maxRecDepth 100000 in
theorem nTDet (s : State) :
    DetH (AArch64_BlocknTFaults 0#1 (BitVec.ofNat 64 (1 <<< 16))) (AArch64_BlocknTFaults 0#1
        (BitVec.ofNat 64 (1 <<< 16))) s Eq := by
  apply DetH.regsVal
  let cfg (r : Regs) := featureAt r .FEAT_BBM &&
    (Register.__block_bbm_implemented.get r == 1 || Register.__block_bbm_implemented.get r == 2)
  have eval (t : State) :
      AArch64_BlocknTFaults 0#1 (BitVec.ofNat 64 (1 <<< 16)) t = .ok (cfg t.regs) t := by
    have policy : __IMPDEF_boolean "BBM level 1 or 2 support nT bit causes Translation Fault" t =
        .ok true t := rfl
    have levels : __IMPDEF_integer "Block BBM support level" t =
        .ok (Register.__block_bbm_implemented.get t.regs) t := rfl
    have pass : ArmFull.assert
        (16 <b Sail.BitVec.length (BitVec.ofNat 64 (1 <<< 16)))
            "sail-inputs/03-v8_base.sail:24866.34-24866.35" =
        (pure () : SailM Unit) := rfl
    cases feature : featureAt t.regs .FEAT_BBM
    · simp only [AArch64_BlocknTFaults, HaveBlockBBM, IsaWitness.Std.feature_run, feature, cfg,
        bind, EStateM.bind, pure, EStateM.pure, Bool.not_false, ↓reduceIte, Bool.false_and]
    · simp only [AArch64_BlocknTFaults, HaveBlockBBM, IsaWitness.Std.feature_run, feature, cfg,
        AArch64_BlockBBMSupportLevel, levels, policy, pass, bind, EStateM.bind, pure, EStateM.pure,
        BitVec.reduceBEq, Bool.false_eq_true, Bool.not_true, ↓reduceIte, Bool.true_and]
      have bit : (BitVec.setWidth 1
          (BitVec.join1 [BitVec.access (BitVec.ofNat 64 (1 <<< 16)) 16])) = 1#1 := rfl
      simp only [bit, BitVec.reduceBEq, Bool.and_true]
  exact fun t t' same => ⟨_, eval t, by rw [eval, same]⟩

set_option maxHeartbeats 800000 in
set_option maxRecDepth 100000 in
theorem mairDet (s : State) (attr : BitVec 8) :
    DetH (S1ConstrainUnpredictableRESMAIR attr true) (S1ConstrainUnpredictableRESMAIR attr true) s
        Eq := by
  unfold S1ConstrainUnpredictableRESMAIR
  det_tac

private theorem frameSkip (sites : List Nat) (s : State) : Frame s (skipState sites s) := by
  induction sites generalizing s with
  | nil => exact Frame.refl s
  | cons l ls ih =>
      exact (show Frame s (bumpState l s) from ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩).trans (ih _)

theorem currentSecurityEval (s : State) (el : s.regs.PSTATE.EL = EL0)
    (above : noAArch32Above s.regs) (enc : SecurityEncodingValid s.regs) :
    EvalTo (CurrentSecurityState ()) s (security0 s.regs) := by
  intro t same
  have h : t.regs.PSTATE.EL = EL0 := by rw [same, el]
  unfold CurrentSecurityState
  have eqRun := securityStateAtEL_run' _ h t (same.symm ▸ above) (same.symm ▸ enc)
  conv at eqRun => rhs; rw [same]
  exact ⟨_, eqRun, frameSkip _ _⟩

/-- Re-evaluation of a defined EL0 translation configuration depends on the same
registers. The model can draw new unspecified TTW fields. Every field selected by `cfgAt` is
in the deterministic projection `wpProj`. -/
private theorem s1en_det (r : Regime) (hr : isV1Regime r = true) (a : AccessType) (s0 : State) :
    DetH (AArch64_S1Enabled r a) (AArch64_S1Enabled r a) s0 (fun x y => x = y) := by
  cases r <;> simp [isV1Regime] at hr <;> (unfold AArch64_S1Enabled; det_tac)

theorem cfgAt_some_of_regs {s t : State} {va : BitVec 64} {c : Cfg}
    (config : cfgAt s va = some c) (regs : t.regs = s.regs) : cfgAt t va = some c := by
  obtain ⟨w, f⟩ := cfgAt_facts config
  obtain ⟨wt, _, runWp, _, proj⟩ := wp_det f rfl t regs
  simp only [wpProj, Prod.mk.injEq] at proj
  obtain ⟨tg, tx, tbi, tbid, e0pd, hpd, ha, hd, wxn, ee, mair, ps, d128, ds, pie, aie, mtx, haft,
      pnch⟩ := proj
  have atT {α : Type} {q : SailM α} (det : DetH q q s Eq) :
      runVal q t = runVal q s := runVal_same_regs det regs
  refine cfgAt_of_facts (wp := wt) {
    regime := (atT (regime0_det s)).trans f.regime
    v1 := f.v1
    s1 := (atT (s1en_det c.regime f.v1 _ s)).trans f.s1
    el2 := by simpa only [atT (el2Enabled_det s)] using f.el2
    tlb := by simpa only [regs] using f.tlb
    rme := (atT (rme_det s)).trans f.rme
    wpRun := by simp only [runVal, runWp]
    zero := by simpa only [d128, ds, pie, aie, mtx, haft, pnch] using f.zero
    tg := by
      obtain ⟨g, dg, has⟩ := f.tg
      exact ⟨g, by simpa only [tgDecode, regs] using dg, (atT (haveS1TG_det g s)).trans has⟩
    poe := by simpa only [atT (poeDet c.regime _ s f.v1)] using f.poe
    txsz := by
      simpa only [d128, ds, tg, tx, atT (minTxSZ_det c.regime w.d128 w.ds w.tgx s),
        atT (maxTxSZ_det w.tgx s)] using f.txsz
    mair := by simpa only [mair, atT (mairDet s _)] using f.mair
    epd := by simpa only [atT (s1epd_det c.regime va s f.v1)] using f.epd
    ttbr := by simpa only [atT (ttbrDet c.regime va s f.v1)] using f.ttbr
    lpa := (atT (lpaDet s)).trans f.lpa
    pamax := by simpa only [atT (paMaxDet s)] using f.pamax
    oa := by simpa only [d128, ps, tg, atT (addressSizeDet s w.d128 w.ps w.tgx)] using f.oa
    dc := (atT (dcache_det c.regime s f.v1)).trans f.dc
    ic := (atT (icacheDet c.regime s f.v1)).trans f.ic
    contig := (atT (contiguousDet s)).trans f.contig
    nT := (atT (nTDet s)).trans f.nT
    tgx := f.tgx.trans tg.symm
    txszEq := by simpa only [tx] using f.txszEq
    tbi := by simpa only [tbi] using f.tbi
    tbid := by simpa only [tbid] using f.tbid
    e0pd := by simpa only [e0pd] using f.e0pd
    hpd := by simpa only [hpd] using f.hpd
    ha := by simpa only [ha] using f.ha
    hd := by simpa only [hd] using f.hd
    wxn := by simpa only [wxn] using f.wxn
    ee := by simpa only [ee] using f.ee
    ps52 := by simpa only [ps] using f.ps52
    mairEq := f.mairEq.trans mair.symm }

/-- EL0 translation configuration selection depends only on the register file.
The walk parameters' unspecified fields can still change with the oracle. -/
theorem cfgAt_regs_only : CfgAtRegsOnly := by
  intro s t va regs
  cases h : cfgAt s va with
  | some c => exact cfgAt_some_of_regs h regs
  | none =>
    cases he : cfgAt t va with
    | none => rfl
    | some c =>
      have bad := cfgAt_some_of_regs he regs.symm
      rw [h] at bad
      contradiction

/-- The same-register configuration fact for a successful non-secure query. -/
theorem cfgAt_ns_same_regs {s t : State} {va : BitVec 64} {c : Cfg}
    (config : cfgAt s va = some c) (_ss : EvalTo (CurrentSecurityState ()) s .SS_NonSecure)
    (regs : t.regs = s.regs) : cfgAt t va = some c :=
  cfgAt_some_of_regs config regs

/-- The non-secure configuration frame used by the fetch producer. -/
theorem cfgAt_ns_eq_of_regs {s t : State} {va : BitVec 64}
    (_ss : EvalTo (CurrentSecurityState ()) s .SS_NonSecure)
    (regs : t.regs = s.regs) : cfgAt t va = cfgAt s va :=
  cfgAt_regs_only s t va regs

theorem runVal_ok {α : Type} {m : SailM α} {s t : State} {v : α}
    (h : m s = .ok v t) : runVal m s = some v := by simp only [runVal, h]

theorem scope_security {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope s va acc c) :
    SecurityEncodingValid s.regs ∧ security0 s.regs = .SS_NonSecure := by
  obtain ⟨_, facts⟩ := cfgAt_facts scope.cfg
  have noRME : featureAt s.regs .FEAT_RME = false := by
    have h := facts.rme
    unfold HaveRME runVal at h
    rw [IsaWitness.Std.feature_run] at h
    exact Option.some.inj h
  have valid : SecurityEncodingValid s.regs := by
    intro h
    rw [noRME] at h
    contradiction
  obtain ⟨_, eqRun, _⟩ := currentSecurityEval s scope.execEL0 scope.noA32 valid s rfl
  have cur := runVal_ok eqRun
  rw [scope.curSS, Option.some.injEq] at cur
  exact ⟨valid, cur.symm.trans scope.nonsecure⟩

theorem scope_nonsecure_eval {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope s va acc c) : EvalTo (CurrentSecurityState ()) s .SS_NonSecure := by
  obtain ⟨enc, sec⟩ := scope_security scope
  exact sec ▸ currentSecurityEval s scope.execEL0 scope.noA32 enc

/-- The translation scope persists when its register file and physical memory are preserved.
This permits occurrence advances before the actual call into the translator. -/
theorem inScope_same_regs_mem {s t : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope s va acc c) (regs : t.regs = s.regs) (mem : t.mem = s.mem) : InScope t va acc c
        := by
  have v1 := (cfgAt_facts scope.cfg).choose_spec.v1
  have raw : memOf t = memOf s := by unfold memOf; rw [mem]
  refine {
    cfg := cfgAt_some_of_regs scope.cfg regs
    el0 := scope.el0
    nonsecure := scope.nonsecure
    kind := scope.kind
    plain := scope.plain
    s1on := (runVal_same_regs (s1en_det c.regime v1 acc.acctype s) regs).trans scope.s1on
    execEL0 := by simpa only [regs] using scope.execEL0
    aarch64 := by simpa only [regs] using scope.aarch64
    aa64el0 := by simpa only [regs] using scope.aa64el0
    noA32 := by simpa only [regs] using scope.noA32
    curSS := (runVal_same_regs (css_det s) regs).trans scope.curSS
    noSPE := by simpa only [regs] using scope.noSPE
    debugQuiet := by simpa only [regs, runVal_same_regs (gde_det s) regs,
      runVal_same_regs (halt_det s) regs] using scope.debugQuiet
    descMem := by simpa only [raw, mem] using scope.descMem }


end IsaWitness.Std.Translate.Proof
