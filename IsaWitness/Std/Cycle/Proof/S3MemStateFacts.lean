/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3ReachExecInv
public import IsaWitness.Std.Cycle.Proof.S3ExcCallsRunOK
public import IsaWitness.Std.Kit.LoadStore.BigEndian
public import IsaWitness.Std.Arch.Memory.Defs.StoreStmt
public import IsaWitness.Std.UserView.UserView.El0ReleaseQueries
public import IsaWitness.Std.Arch.Translate.Internal.Facts
public import IsaWitness.Std.Arch.Memory.Internal.StoreUnaligned
import all IsaWitness.Std.Arch.Memory.Internal.StoreUnaligned
public import IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Proof.S3ReachExecInv
public import IsaWitness.Std.Cycle.Proof.S3Fetch
import all IsaWitness.Std.Cycle.Proof.S3Fetch
public import IsaWitness.Std.Cycle.Proof.S3PartsSat
import all IsaWitness.Std.Cycle.Proof.S3PartsSat
public import IsaWitness.Std.Cycle.Kit.Pilot.Internal.ExecInvSat
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ExecInvSat

/-!
# S3 Gaps 4–8b & Gap 15 (query / defect): State-fact derivations from `ExecInvW` + `DataMemoryBacked`

Derives the state-side premises of memory calls, `Call.query`, and `Call.defect` directly from
`ExecInvW W sX u`, `DataMemoryBacked sX`, and `S3HypBase` + `ReachExec`:

* `reachExec_noLdxpDefect`: `S3HypBase` + `ReachExec` gives `LdxpOverlap128Word w = false`.
* `reachExec_noImpDefSys`: `S3HypBase` + `ReachExec` gives `ImpDefSysWord w = false`.
* `execInvW_featureImpl_eq` / `execInvW_featureAt_eq`: `ExecInvW` preserves `FeatureImpl`.
* `query_runOK2` + `bigEndPre_of_execInvW`: closes `Call.query` whenever `q.pre u.regs` holds, and
  discharges `bigEndPre u.regs` directly from `ExecInvW`.
* `bigEndian_false_of_execInvW`: derives `Translate.runVal (BigEndian acctype) u = some false`
  (for `acctype ≠ AccessType_NV2`) from `DataMemoryBacked sX` + `ExecInvW W sX u`.
* `takenInv_walkBacked` / `takenInv_pageBacked`: derives walk-descriptor backing, MMIO avoidance,
  56-bit PA bound (`pa + n ≤ 2^56`), and post-`applyUpdate` byte backing from `DataMemoryBacked sX`
  and `TakenInv sX u`.
* `inScope_of_execInvW`: derives `∃ c, Translate.InScope u va acc c` from `DataMemoryBacked sX` +
  `ExecInvW W sX u` + pure Q-side `acc` shape.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-! ## `ReachExec` → `LdxpOverlap128Word w = false` (Gap 15 `defect`) -/

/-- Any instruction word reached by `ReachExec` under `S3HypBase` avoids `ModelDefect.ldxpOverlap128`. -/
theorem reachExec_noLdxpDefect {inv : InventoryWitnesses} {s : IsaWitness.Std.State} {c : Translate.Cfg}
    {acc : AccessDescriptor} (H : S3HypBase inv s c acc) {sF sX : IsaWitness.Std.State}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32} (hReach : ReachExec s sF sX drawn w) :
    LdxpOverlap128Word w = false := by
  obtain ⟨s4, hRF, hFetch, _⟩ := hReach
  obtain ⟨w', hEqW, _, _, alt, halt, pa, attrs, nG, gp, hok, hw⟩ :=
    fetchInstr_ok_facts inv s c acc H H.hnoReset H.noResidual H.hnoIllegal H.syncCfg H.nonSecure
      s4 drawn hRF (.__A64, w) sF hFetch
  have hwEq : w = w' := (Prod.mk.inj hEqW).2
  rw [hwEq, hw]
  exact H.noLdxpDefect alt halt pa attrs nG gp hok

/-- Any instruction word reached by `ReachExec` under `S3HypBase` is outside the IMPLEMENTATION DEFINED system
register / operation space (`ImpDefSysWord`, the scope of the signed `S3HypBase.noImpDefSys`; decision 109 D1). -/
theorem reachExec_noImpDefSys {inv : InventoryWitnesses} {s : IsaWitness.Std.State} {c : Translate.Cfg}
    {acc : AccessDescriptor} (H : S3HypBase inv s c acc) {sF sX : IsaWitness.Std.State}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32} (hReach : ReachExec s sF sX drawn w) :
    ImpDefSysWord w = false := by
  obtain ⟨s4, hRF, hFetch, _⟩ := hReach
  obtain ⟨w', hEqW, _, _, alt, halt, pa, attrs, nG, gp, hok, hw⟩ :=
    fetchInstr_ok_facts inv s c acc H H.hnoReset H.noResidual H.hnoIllegal H.syncCfg H.nonSecure
      s4 drawn hRF (.__A64, w) sF hFetch
  have hwEq : w = w' := (Prod.mk.inj hEqW).2
  rw [hwEq, hw]
  exact H.noImpDefSys alt halt pa attrs nG gp hok

/-! ## Register preservation across `ExecInvW` -/

private theorem execInvW_entry_b64 {W : Footprint} {sX u : IsaWitness.Std.State}
    (hI : ExecInvW W sX u) (k : Bank_BitVec_64) (hk : Loc.bBitVec_64 k ∈ Exception.Iesb.entryReadLocs) :
    u.regs.bank_BitVec_64 k = sX.regs.bank_BitVec_64 k :=
  (agree_b64 hI.1.2 k hk).symm

/-- `ExecInvW` preserves `FeatureImpl`. -/
theorem execInvW_featureImpl_eq {W : Footprint} {sX u : IsaWitness.Std.State}
    (hI : ExecInvW W sX u) : u.regs.FeatureImpl = sX.regs.FeatureImpl := by
  have hmem : Loc.field .FeatureImpl ∈ Exception.Iesb.entryReadLocs := by
    rw [Exception.Iesb.entryReadLocs_eq]; simp
  have h := congrArg (fun r : Regs => r.FeatureImpl) (hI.1.2 (.field .FeatureImpl) hmem)
  simpa only [Loc.copy] using h.symm

/-- `ExecInvW` preserves every `featureAt`. -/
theorem execInvW_featureAt_eq {W : Footprint} {sX u : IsaWitness.Std.State}
    (hI : ExecInvW W sX u) (f : Feature) : featureAt u.regs f = featureAt sX.regs f := by
  simp only [featureAt, execInvW_featureImpl_eq hI]

/-! ## Gap 15 (`Call.query`) -/

/-- Any `RegQuery` whose precondition holds at `u` preserves `ExecInvW` and never raises. -/
theorem query_runOK2 {W : Footprint} {sX u : IsaWitness.Std.State} {β : Type}
    (hI : ExecInvW W sX u) (q : RegQuery β) (hpre : q.pre u.regs) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) ((Call.query q).run u) := by
  obtain ⟨_, t, hrun, hr, hm, ht, _⟩ := q.declared.1 u hpre
  simpa only [Call.run, hrun, RunOK2] using execInvW_same hr hm ht hI

/-- `ExecInvW` directly discharges `LdstKit.BigEnd.bigEndPre u.regs` (the precondition of `bigEndianQuery`). -/
theorem bigEndPre_of_execInvW {W : Footprint} {sX u : IsaWitness.Std.State}
    (hI : ExecInvW W sX u) : LdstKit.BigEnd.bigEndPre u.regs := by
  have hu := hI.1.1.1.1.user
  exact ⟨hu.el0, hu.aarch64, hu.noAArch32Above, hu.aa64el0⟩

/-! ## Gaps 4–8b: `BigEndian` transport -/

private theorem execInvW_bigEnd0_eq {W : Footprint} {sX u : IsaWitness.Std.State}
    (hI : ExecInvW W sX u) : LdstKit.BigEnd.bigEnd0 u.regs = LdstKit.BigEnd.bigEnd0 sX.regs := by
  have hFI := execInvW_featureImpl_eq hI
  have hHCR := execInvW_entry_b64 hI .HCR_EL2 (by rw [Exception.Iesb.entryReadLocs_eq]; simp)
  have hSCR := execInvW_entry_b64 hI .SCR_EL3 (by rw [Exception.Iesb.entryReadLocs_eq]; simp)
  have hS1 := execInvW_entry_b64 hI .SCTLR_EL1 (by rw [Exception.Iesb.entryReadLocs_eq]; simp)
  have hS2 := execInvW_entry_b64 hI .SCTLR_EL2 (by rw [Exception.Iesb.entryReadLocs_eq]; simp)
  unfold LdstKit.BigEnd.bigEnd0 LdstKit.sctlr0 SimdAccess.hostAt SimdAccess.el2At SimdAccess.hostBits
    SimdAccess.hasEL2 SimdAccess.hasEL3 SimdAccess.nonSecure SimdAccess.secureEL2 SimdAccess.secureEL2Allowed
  simp only [Register.HCR_EL2, Register.SCR_EL3, Register.SCTLR_EL1, Register.SCTLR_EL2,
    Regs.ref_BitVec_64, featureAt, hFI, hHCR, hSCR, hS1, hS2]
  rfl

/-- `BigEndian acctype` evaluates to `some false` at any `u` satisfying `ExecInvW W sX u` under
`DataMemoryBacked sX` (for any `acctype ≠ AccessType_NV2`). -/
theorem bigEndian_false_of_execInvW {W : Footprint} {sX u : IsaWitness.Std.State}
    (hB : DataMemoryBacked sX) (hI : ExecInvW W sX u)
    (acctype : AccessType) (hNotNV2 : (acctype == AccessType.AccessType_NV2) = false) :
    Translate.runVal (BigEndian acctype) u = some false := by
  have hPreU : LdstKit.BigEnd.bigEndPre u.regs := bigEndPre_of_execInvW hI
  have hPreX : LdstKit.BigEnd.bigEndPre sX.regs := by
    have hEL : sX.regs.PSTATE.EL = u.regs.PSTATE.EL := by
      have h := congrArg (fun r : Regs => r.PSTATE.EL)
        (hI.1.2 (.pstate .EL) (by rw [Exception.Iesb.entryReadLocs_eq]; simp))
      simpa only [Loc.copy, PField.get, PField.set] using h
    have hNRW : sX.regs.PSTATE.nRW = u.regs.PSTATE.nRW := by
      have h := congrArg (fun r : Regs => r.PSTATE.nRW)
        (hI.1.2 (.pstate .nRW) (by rw [Exception.Iesb.entryReadLocs_eq]; simp))
      simpa only [Loc.copy, PField.get, PField.set] using h
    have hFI := execInvW_featureImpl_eq hI
    refine ⟨hEL.trans hPreU.1, hNRW.trans hPreU.2.1, ?_, ?_⟩
    · simp only [Regime.noAArch32Above, featureAt, ← hFI]; exact hPreU.2.2.1
    · simp only [featureAt, ← hFI]; exact hPreU.2.2.2
  have hRunU : Translate.runVal (BigEndian acctype) u = some (LdstKit.BigEnd.bigEnd0 u.regs) := by
    unfold Translate.runVal
    rw [LdstKit.BigEnd.bigEndian_run' acctype hNotNV2 u hPreU]
  have hRunX : Translate.runVal (BigEndian acctype) sX = some (LdstKit.BigEnd.bigEnd0 sX.regs) := by
    unfold Translate.runVal
    rw [LdstKit.BigEnd.bigEndian_run' acctype hNotNV2 sX hPreX]
  rw [hRunU, execInvW_bigEnd0_eq hI, ← hRunX]
  exact hB.littleEndian acctype

theorem alignmentEnforced_of_regime {t : IsaWitness.Std.State} {reg : Regime}
    (hEL : t.regs.PSTATE.EL = 0#2) (h32 : Regime.noAArch32Above t.regs)
    (hv1 : Translate.isV1Regime reg = true)
    (hReg : Translate.runVal (TranslationRegime EL0) t = some reg) :
    Translate.runVal (AlignmentEnforced ()) t =
      some (if reg == .Regime_EL20 then
        _get_SCTLR_EL2_Type_A (Register.SCTLR_EL2.get t.regs) == 1#1
      else
        _get_SCTLR_EL1_Type_A (Register.SCTLR_EL1.get t.regs) == 1#1) := by
  have hRun : ∃ t', TranslationRegime EL0 t = .ok reg t' ∧ t'.regs = t.regs := by
    have hev := Translate.Proof.EvalTo.ofDetH (Translate.Proof.regime0_det t) hReg rfl
    obtain ⟨t', htr, hfr⟩ := hev t rfl
    exact ⟨t', htr, hfr.1⟩
  obtain ⟨t', htr, hregs⟩ := hRun
  have hEL0 : (Register.PSTATE.get t.regs).EL = EL0 := hEL
  unfold Translate.runVal AlignmentEnforced
  simp only [PreSail.readReg, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
    pure, EStateM.pure, hEL0, htr]
  cases reg <;> simp only [Translate.isV1Regime] at hv1
  all_goals try cases hv1
  · change some (_get_SCTLR_EL2_Type_A (Register.SCTLR_EL2.get t'.regs) == 1#1) = _
    rw [hregs]; rfl
  · dsimp only
    have hUsing : ∀ (s : IsaWitness.Std.State), s.regs = t'.regs →
        ELUsingAArch32 EL1 s = .ok false (Regime.elUsing EL1 s).2 := fun s hs => by
      have h32' : Regime.noAArch32Above s.regs := hs.symm ▸ hregs.symm ▸ h32
      rw [Regime.elUsing_run EL1 s (by decide), Regime.elUsing_false EL1 s h32' (by decide)]
    simp only [PreSail.occLabel, PreSail.undefined_bitvector_at, PreSail.chooseAt,
      bind, get, getThe, MonadStateOf.get, pure,
      modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, EStateM.bind, EStateM.get, EStateM.pure]
    have hU1 : ELUsingAArch32 EL1
        { regs := t'.regs, choiceState := t'.choiceState,
          choiceOcc := t'.choiceOcc.insert 771 (t'.choiceOcc.getD 771 0 + 1), mem := t'.mem,
          tags := t'.tags, cycleCount := t'.cycleCount, sailOutput := t'.sailOutput,
          events := t'.events } =
        .ok false (Regime.elUsing EL1
        { regs := t'.regs, choiceState := t'.choiceState,
          choiceOcc := t'.choiceOcc.insert 771 (t'.choiceOcc.getD 771 0 + 1), mem := t'.mem,
          tags := t'.tags, cycleCount := t'.cycleCount, sailOutput := t'.sailOutput,
          events := t'.events }).2 := hUsing _ rfl
    rw [hU1]
    simp only [Bool.false_eq_true, ↓reduceIte, EStateM.bind, EStateM.get, EStateM.pure,
      Regime.elUsing_regs, hregs]
    rfl

/-- `AlignmentEnforced ()` evaluates identically at `u` and `sX` under `DataMemoryBacked sX` + `ExecInvW`. -/
theorem alignmentEnforced_eq_of_execInvW {W : Footprint} {sX u : IsaWitness.Std.State}
    (hB : DataMemoryBacked sX) (hI : ExecInvW W sX u) :
    Translate.runVal (AlignmentEnforced ()) u = Translate.runVal (AlignmentEnforced ()) sX := by
  have hPreU := bigEndPre_of_execInvW hI
  have hFI := execInvW_featureImpl_eq hI
  have hELX : sX.regs.PSTATE.EL = 0#2 := by
    have h := congrArg (fun r : Regs => r.PSTATE.EL)
      (hI.1.2 (.pstate .EL) (by rw [Exception.Iesb.entryReadLocs_eq]; simp))
    simpa only [Loc.copy, PField.get, PField.set, hPreU.1] using h
  have hNo32X : Regime.noAArch32Above sX.regs := by
    simp only [Regime.noAArch32Above, featureAt, ← hFI]; exact hPreU.2.2.1
  obtain ⟨c, hcX⟩ := Option.isSome_iff_exists.mp (hB.cfg 0#64)
  have hcU : Translate.cfgAt u 0#64 = some c := (hI.1.1.2.2.2.2.1 0#64).trans hcX
  obtain ⟨_, hFX⟩ := Translate.Proof.cfgAt_facts hcX
  obtain ⟨_, hFU⟩ := Translate.Proof.cfgAt_facts hcU
  rw [alignmentEnforced_of_regime hPreU.1 hPreU.2.2.1 hFU.v1 hFU.regime,
      alignmentEnforced_of_regime hELX hNo32X hFX.v1 hFX.regime]
  have hS1 := execInvW_entry_b64 hI .SCTLR_EL1 (by rw [Exception.Iesb.entryReadLocs_eq]; simp)
  have hS2 := execInvW_entry_b64 hI .SCTLR_EL2 (by rw [Exception.Iesb.entryReadLocs_eq]; simp)
  simp only [Register.SCTLR_EL1, Register.SCTLR_EL2, Regs.ref_BitVec_64, hS1, hS2]

/-- Transport `Mem.Store.MemPremises` from instruction start `sX` to any call state `u` with
`ExecInvW W sX u` under `DataMemoryBacked sX` (reducing per-call `MemPremises` obligations to
a single top-level `MemPremises sX`). -/
theorem memPremises_of_execInvW {W : Footprint} {sX u : IsaWitness.Std.State}
    (hB : DataMemoryBacked sX) (hI : ExecInvW W sX u) (hM : Mem.Store.MemPremises sX) :
    Mem.Store.MemPremises u :=
  { lse2 := (execInvW_featureAt_eq hI .FEAT_LSE2).trans hM.lse2
    noMTE2 := (execInvW_featureAt_eq hI .FEAT_MTE2).trans hM.noMTE2
    noAlignCheck := (alignmentEnforced_eq_of_execInvW hB hI).trans hM.noAlignCheck }

/-! ## Gaps 4–8b: `DataMemoryBacked` + `TakenInv` → backing and `InScope` -/

/-- `TakenInv` transports `DataMemoryBacked.walkBacked` from `sX` to `u`. -/
theorem takenInv_walkBacked {sX u : IsaWitness.Std.State}
    (hB : DataMemoryBacked sX) (hTI : TakenInv sX u)
    {va : BitVec 64} {c : Translate.Cfg}
    (hcfg : Translate.cfgAt u va = some c) (hcfgEq : Translate.cfgAt u va = Translate.cfgAt sX va)
    {a : Translate.Access} (hf : a.fetch = false) :
    ∀ d ∈ (Translate.translate c (Translate.memOf u) a va).reads, ∀ i < 8, BackedRam u (d + i) := by
  have hcfgX : Translate.cfgAt sX va = some c := hcfgEq.symm.trans hcfg
  have ⟨hReads, _⟩ := takenInv_translate hTI hcfgX a
  intro d hd i hi
  rw [hReads] at hd
  have hb := hB.walkBacked va c hcfgX a hf d hd i hi
  exact ⟨takenInv_dom hTI _ hb.1, hb.2⟩

/-- `TakenInv` transports `DataMemoryBacked.pageBacked` from `sX` to `u`
for any access of width `n` staying inside its 4 KiB page (`pa % 4096 + n ≤ 4096`). -/
theorem takenInv_pageBacked {sX u : IsaWitness.Std.State}
    (hB : DataMemoryBacked sX) (hTI : TakenInv sX u)
    {va : BitVec 64} {c : Translate.Cfg}
    (hcfg : Translate.cfgAt u va = some c) (hcfgEq : Translate.cfgAt u va = Translate.cfgAt sX va)
    {a : Translate.Access} (hf : a.fetch = false)
    {alt : Translate.Alt} (halt : alt ∈ (Translate.translate c (Translate.memOf u) a va).alts)
    {pa : Nat} {attrs : Translate.Attrs} {nG gp : Bool} (hok : alt.outcome = .ok pa attrs nG gp)
    {n : Nat} (hoff : pa % 4096 + n ≤ 4096) :
    (∀ i < n, Translate.isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
      ∀ i < n, ((Translate.applyUpdate c.ee u.mem alt.update).get? (pa + i)).isSome := by
  have hcfgX : Translate.cfgAt sX va = some c := hcfgEq.symm.trans hcfg
  have ⟨_, hAlts⟩ := takenInv_translate hTI hcfgX a
  obtain ⟨alt0, halt0, hok0⟩ := hAlts alt halt pa attrs nG gp hok
  obtain ⟨hBound, hPage⟩ := hB.pageBacked va c hcfgX a hf alt0 halt0 pa attrs nG gp hok0
  have hpaEq : pa = pageBase pa + pa % 4096 := by
    unfold pageBase; omega
  refine ⟨fun i hi => ?_, by omega, fun i hi => ?_⟩
  · have hbr := hPage (pa % 4096 + i) (by omega)
    have haddr : pageBase pa + (pa % 4096 + i) = pa + i := by omega
    rw [← haddr]
    exact hbr.2
  · have hbr := hPage (pa % 4096 + i) (by omega)
    have haddr : pageBase pa + (pa % 4096 + i) = pa + i := by omega
    have huSome : (u.mem.get? (pa + i)).isSome := takenInv_dom hTI _ (haddr ▸ hbr.1)
    exact Mem.Store.applyUpdate_isSome c.ee u.mem alt.update (pa + i) huSome

/-- `AArch64_S1Enabled` at a v1 regime gives the same result for `AccessType_ASIMD` as for `AccessType_GPR`. -/
private theorem s1Enabled_asimd_eq_gpr {r : Regime} (hv1 : Translate.isV1Regime r = true)
    (u : IsaWitness.Std.State) :
    Translate.runVal (AArch64_S1Enabled r .AccessType_ASIMD) u =
      Translate.runVal (AArch64_S1Enabled r .AccessType_GPR) u := by
  cases r <;> simp only [Translate.isV1Regime] at hv1
  all_goals try cases hv1
  all_goals rfl

/-- Derive `Translate.InScope u va acc c` directly from `DataMemoryBacked sX`, `ExecInvW W sX u`,
and the pure Q-side access descriptor shape. -/
theorem inScope_of_execInvW {W : Footprint} {sX u : IsaWitness.Std.State}
    (hB : DataMemoryBacked sX) (hI : ExecInvW W sX u)
    (va : BitVec 64) (acc : AccessDescriptor)
    (hEl0 : acc.el = EL0) (hNs : acc.ss = SecurityState.SS_NonSecure)
    (hKind : acc.acctype = AccessType.AccessType_GPR ∨ acc.acctype = AccessType.AccessType_ASIMD)
    (hPlain : acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
      acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false) :
    ∃ c : Translate.Cfg, Translate.InScope u va acc c := by
  have hCfgEq : Translate.cfgAt u va = Translate.cfgAt sX va := hI.1.1.2.2.2.2.1 va
  obtain ⟨c, hcX⟩ := Option.isSome_iff_exists.mp (hB.cfg va)
  have hcU : Translate.cfgAt u va = some c := hCfgEq.trans hcX
  obtain ⟨_, hFacts⟩ := Translate.Proof.cfgAt_facts hcU
  have hStep := hI.1.1.1.1
  have hNonSec := hI.1.1.1.2
  have hSec0 : IsaWitness.Std.Mem.security0 u.regs = .SS_NonSecure := by
    unfold IsaWitness.Std.Mem.security0
    simp only [hNonSec.1, hNonSec.2.1, hNonSec.2.2, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
    rfl
  have hCurSS : Translate.runVal (CurrentSecurityState ()) u = some acc.ss := by
    rw [hNs]
    have hcur := IsaWitness.Std.Mem.securityStateAtEL0_run u hStep.user.noAArch32Above hStep.user.securityEncoding
    have hEl0U : u.regs.PSTATE.EL = EL0 := hStep.user.el0
    unfold Translate.runVal CurrentSecurityState
    simp only [bind, EStateM.bind, PreSail.readReg_apply, Register.PSTATE, hEl0U, hcur, hSec0]
  have hS1 : Translate.runVal (AArch64_S1Enabled c.regime acc.acctype) u = some true := by
    rcases hKind with hGpr | hAsimd
    · rw [hGpr]; exact hFacts.s1
    · rw [hAsimd, s1Enabled_asimd_eq_gpr hFacts.v1 u]; exact hFacts.s1
  have hFetchFalse : (Translate.accessOf acc true).fetch = false := by
    unfold Translate.accessOf
    rcases hKind with h | h <;> rw [h] <;> rfl
  refine ⟨c, {
    cfg := hcU
    el0 := hEl0
    nonsecure := hNs
    kind := by rcases hKind with h | h; exact .inl h; exact .inr (.inr h)
    plain := hPlain
    s1on := hS1
    execEL0 := hStep.user.el0
    aarch64 := hStep.user.aarch64
    aa64el0 := hStep.user.aa64el0
    noA32 := hStep.user.noAArch32Above
    curSS := hCurSS
    noSPE := hStep.off.speIdle
    debugQuiet := UserView.el0_scope_debug hStep.user hStep.off hNonSec.1 hSec0
    descMem := by
      intro a ha i hi
      have hbr := takenInv_walkBacked hB hI.1.1.2.2.2.2.2 hcU hCfgEq hFetchFalse a ha i hi
      have hm := hbr.2
      unfold Translate.isMMIO at hm
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hm
      exact ⟨hbr.1, hm.1, hm.2⟩
  }⟩

/-! ## Non-vacuous witness -/

/-- Non-vacuous witness exercising `query_runOK2`, `bigEndPre_of_execInvW`, and `reachExec_noLdxpDefect`. -/
theorem s3_memStateFacts_sat :
    ∃ (sX : IsaWitness.Std.State) (w : BitVec 32),
      LdxpOverlap128Word w = false ∧
      LdstKit.BigEnd.bigEndPre sX.regs ∧
      RunOK2 (ExecInvW [.bInt .SEE] sX) (ExecW sX) (ExcTakenDone [.bInt .SEE] sX)
        ((Call.query (LdstKit.BigEnd.bigEndianQuery .AccessType_GPR rfl)).run sX) := by
  obtain ⟨inv, s, c, acc, sF, sX, drawn, w, _, hHyp, hReach, _⟩ := s3_reachExec_sat
  have hNo := reachExec_noLdxpDefect hHyp hReach
  obtain ⟨sP, hExec⟩ := execInv_pilot
  have hStart : ExecInvW [.bInt .SEE] sP sP := ⟨hExec, Exception.restore_self [.bInt .SEE] sP.regs⟩
  have hPre := bigEndPre_of_execInvW hStart
  have hQ := query_runOK2 hStart (LdstKit.BigEnd.bigEndianQuery .AccessType_GPR rfl) hPre
  exact ⟨sP, w, hNo, hPre, hQ⟩


end

end IsaWitness.Std.Cycle.Proof
