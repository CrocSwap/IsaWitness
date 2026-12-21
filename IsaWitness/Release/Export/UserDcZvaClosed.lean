/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.NoDataV3
import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.CycleSysFrames.F03
import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.WalkV3.Address
import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.S3DcVa.Receipts
import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.UserDcZva.ZeroDataAbort
import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.NoSveTraceEq
import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.S3TypedWalkTraceV3
import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.UserDcZva.CacheAbortQuiet
import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.UserDcZva.ZeroLoopTyped
public import IsaWitness.ModelIface.Arch.Export.UserCacheWalkUpdate
public import IsaWitness.ModelIface.Arch.Export.DcTranslate
public import IsaWitness.ModelIface.Step.Export.UserDcZvaB
public import IsaWitness.ModelIface.Step.Export.UserDcZvaD
public import IsaWitness.ModelIface.Step.Export.UserZeroLoopTyped
public import IsaWitness.ModelIface.Step.Export.UserFetchPayload
public import IsaWitness.Cycle.Export.S3

/-! # User D1197: Sail-closed DC/IC/DCZero walk controls, V3 quietness & aborts
(Rows 123, 143, 150, 157, 165, 172) -/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Regime IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Exception IsaWitness.Std.Leak
open IsaWitness.ModelIface.Arch.Export.UserCacheWalkUpdate
open IsaWitness.ModelIface.Step.Export.UserZeroLoopTyped

namespace IsaWitness.Release.Export.UserDcZvaClosed
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- Extract `u.regs = x.regs` and logged `Event.memRead` inclusion in `translate.reads`
directly from `DcScope` via `cache_walk_update_logged` (D1197: zero assumed walk logs). -/
theorem cache_walk_regs_and_reads
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    {x u : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg} {size : Int}
    {ad : AddressDescriptor}
    (scope : DcScope x va acc c)
    (tr : AArch64_TranslateAddress va acc true size x = .ok ad u) :
    u.regs = x.regs ∧
      ∀ pa len v k tag, Event.memRead pa len v k tag ∈ eventDelta x u →
        pa ∈ (translate c (memOf x) (accessOf acc true) va).reads := by
  obtain ⟨ad', u', hrun, _, up, evs, _, hregs, _, _, _, hExt, hMemEv, _, hLu⟩ :=
    cache_walk_update_logged scope size
  rw [tr] at hrun
  obtain ⟨rfl, rfl⟩ := EStateM.Result.ok.inj hrun
  refine ⟨hregs, fun pa len v k tag hmem => ?_⟩
  have hEv : Event.memRead pa len v k tag ∈ evs := by
    rw [← hExt]; exact hmem
  have hIn : (false, pa, len) ∈ memAccesses evs := by
    unfold memAccesses
    exact List.mem_filterMap.mpr ⟨Event.memRead pa len v k tag, hEv, rfl⟩
  rw [hMemEv, accessesOf.eq_def] at hIn
  rcases List.mem_append.mp hIn with hRd | hUp
  · obtain ⟨a, ha, heq⟩ := List.mem_map.mp hRd
    have hpa : a = pa := (Prod.mk.inj (Prod.mk.inj heq).2).1
    exact hpa ▸ ha
  · cases hup : up with
    | none => rw [hup] at hUp; cases hUp
    | some lu =>
      rw [hup] at hUp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hUp
      rcases hUp with h1 | h2
      · have hpa : pa = lu.addr := (Prod.mk.inj (Prod.mk.inj h1).2).1
        exact hpa ▸ (hLu lu hup).1
      · cases (Prod.mk.inj h2).1

/-- **D1174/D1197 `ZeroControls` (Row 150)**: derive all walk controls (`__tlb_enabled = false`,
`FEAT_RME = false`, `TranslationRegime EL0 = some .Regime_EL20`, `MDSCR_EL1.MDE = 0`,
`EDSCR.HDE = 0`) and `FEAT_MTE2 = false`, `FEAT_TME = false` at any actual `ExecInvW W x s`
state under `GapCtx canon W x` (using `hde_of_off`, no `bv_decide`, no Sail unfolding). -/
theorem zero_controls {canon : InventoryWitnesses}
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Step.StepFacts]
    [hTF : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [hF : IsaWitness.Cycle.Proof.S3V2Top.Facts canon]
    {W : Footprint} {x s : State}
    (gap : GapCtx canon W x) (inv : ExecInvW W x s)
    (host : Translate.runVal (TranslationRegime EL0) x = some .Regime_EL20) :
    Register.__tlb_enabled.get s.regs = false ∧ featureAt s.regs .FEAT_RME = false ∧
    Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20 ∧
    _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s.regs) = 0#1 ∧
    _get_EDSCR_Type_HDE (Register._EDSCR.get s.regs) = 0#1 ∧
    featureAt s.regs .FEAT_MTE2 = false ∧ featureAt s.regs .FEAT_TME = false := by
  obtain ⟨invI, start, c0, acc0, sF, drawn, w, h, reach⟩ := gap.reach
  obtain ⟨_, ram, _, hFix⟩ := hF.reachExec_execInv h reach
  have hFeat : s.regs.FeatureImpl = start.regs.FeatureImpl := by
    have ha := inv.1.2 (.field .FeatureImpl) (by decide)
    exact (congrArg Regs.FeatureImpl ha).symm.trans hFix
  have hMte : featureAt s.regs .FEAT_MTE2 = false := by
    have h0 := h.memCfg.noMTE2
    unfold featureAt at h0 ⊢
    rw [hFeat]
    exact h0
  obtain ⟨c, hcx⟩ := Option.isSome_iff_exists.mp (ram.cfg 0#64)
  have hcs : Translate.cfgAt s 0#64 = some c := (inv.1.1.2.2.2.2.1 0#64).trans hcx
  obtain ⟨_, Fx⟩ := hTF.cfgAt_facts hcx
  obtain ⟨_, Fs⟩ := hTF.cfgAt_facts hcs
  have hreg : c.regime = .Regime_EL20 := Option.some.inj (Fx.regime.symm.trans host)
  exact ⟨Fs.tlb, inv.1.1.1.2.1, hreg ▸ Fs.regime, inv.1.1.1.1.off.mdscr.2,
    IsaWitness.Std.Leak.FetchND.V3.hde_of_off inv.1.1.1.1.off, hMte, inv.1.1.2.1.1.2.1⟩

/-- **D1197 `ZeroLoopTyped` / `ZeroLoopV3T` (Rows 143 & 123)**: derive `AArch64_DataMemZero`
V3-empty and SVE-free directly from `DcScope` + walk controls, with zero assumed walk logs or
read-inclusion premises. -/
theorem zeroLoop_noDataV3_closed
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [IsaWitness.ModelIface.Step.StepFacts]
    {s t : State} {regval va : BitVec 64} {acc : AccessDescriptor} {c : Cfg} {size : Int}
    (hk : acc.acctype = .AccessType_DCZero)
    (scope : DcScope (bumpState 1677 s) va acc c)
    (hmte : featureAt s.regs .FEAT_MTE2 = false)
    (htme : featureAt s.regs .FEAT_TME = false)
    (htlb : Register.__tlb_enabled.get s.regs = false)
    (hrme : featureAt s.regs .FEAT_RME = false)
    (hreg : runVal (TranslationRegime EL0) (bumpState 1677 s) = some .Regime_EL20)
    (hmde : _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s.regs) = 0#1)
    (hhde : _get_EDSCR_Type_HDE (Register._EDSCR.get s.regs) = 0#1)
    (hr : AArch64_DataMemZero regval va acc size s = .ok () t) :
    EventsPrefixZva s t ∧ dataVATraceV3 (eventDelta s t) = [] ∧ NoSveDataZva s t :=
  IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.UserDcZva.ZeroLoopTyped.zeroLoop_noDataV3_of_controls regval va acc size hk s t scope hmte htme htlb hrme hreg hmde
    hhde (fun _ _ tr => (cache_walk_regs_and_reads scope tr).2) hr

/-- **D1197 `CacheAbortQuiet` (Row 157)**: faulting DC/IC cache translation followed by actual
`AArch64_Abort` produces `EventsPrefix x t ∧ NoSveData x t ∧ dataVATraceV3 (eventDelta x t) = []`
directly from `DcScope`, with zero assumed register-preservation or read-inclusion premises. -/
theorem cache_abort_quiet_closed
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]
    {x u t : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg} {size : Int}
    {ad : AddressDescriptor} {e : exception}
    (hk : acc.acctype = .AccessType_DC ∨ acc.acctype = .AccessType_IC)
    (scope : DcScope x va acc c)
    (ram : Cycle.DataMemoryBacked x)
    (htlb : Register.__tlb_enabled.get x.regs = false)
    (hrme : featureAt x.regs .FEAT_RME = false)
    (hreg : runVal (TranslationRegime EL0) x = some .Regime_EL20)
    (hmde : _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get x.regs) = 0#1)
    (hhde : _get_EDSCR_Type_HDE (Register._EDSCR.get x.regs) = 0#1)
    (tr : AArch64_TranslateAddress va acc true size x = .ok ad u)
    (phase : CycleExecReady x) (lcfg : EntryLivenessConfig x.regs)
    (noTme : featureAt x.regs .FEAT_TME = false)
    (noNv2 : featureAt x.regs .FEAT_NV2 = false)
    (shape : TranslationFaultShape ad.fault)
    (data : (ad.fault.access.acctype == .AccessType_IFETCH) = false)
    (hAbort : AArch64_Abort va ad.fault u = .error (.User e) t) :
    EventsPrefix x t ∧ NoSveData x t ∧ dataVATraceV3 (eventDelta x t) = [] := by
  obtain ⟨hregs, hreads⟩ := cache_walk_regs_and_reads scope tr
  exact IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.UserDcZva.CacheAbortQuiet.cache_abort_quiet hk scope.el0 ram scope.cfg htlb hrme hreg hmde hhde tr hregs hreads
    phase lcfg noTme noNv2 shape data hAbort

private theorem nonfetch_quiet_walk [IsaWitness.ModelIface.Step.StepFacts]
    {x u : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    (hbacked : ∀ d ∈ (translate c (memOf x) (accessOf acc true) va).reads,
      Cycle.BackedRam x d)
    (pref : EventsPrefix x u)
    (walk : ∀ e ∈ eventDelta x u, WalkEventV3 e)
    (reads : ∀ pa len v k tag, Event.memRead pa len v k tag ∈ eventDelta x u →
      pa ∈ (translate c (memOf x) (accessOf acc true) va).reads) :
    EventsPrefix x u ∧ NoSveData x u ∧ dataVATraceV3 (eventDelta x u) = [] := by
  have hv3 : dataVATraceV3 (eventDelta x u) = [] := by
    apply IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.S3TypedWalkTraceV3.quiet walk
    rintro _ he pa len v k tag rfl
    have hb := hbacked pa (reads _ _ _ _ _ he)
    exact beq_eq_false_iff_ne.mp (Bool.or_eq_false_iff.mp hb.2).1
  have hlen := IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.NoSveTraceEq.dataVATraceV3_length (eventDelta x u)
  rw [hv3, List.length_nil] at hlen
  have hv2 : dataVATraceV2 (eventDelta x u) = [] := List.length_eq_zero_iff.mp (by omega)
  exact ⟨pref, IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.NoSveTraceEq.noSveData_of_traceEq (hv3.trans hv2.symm), hv3⟩

/-- **D1174/D1197 `ZeroAbortQuiet` (Row 172)**: a faulting `AccessType_DCZero` translation inside
`AArch64_DataMemZero` aborts via `AArch64_Abort`, leaves memory unchanged after the walk
(`t.mem = u.mem`), and satisfies `EventsPrefix s t ∧ NoSveData s t ∧
dataVATraceV3 (eventDelta s t) = []`, with zero assumed register-preservation or read-inclusion
premises. -/
theorem zero_abort_quiet_closed
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]
    {s u t : State} {va regval : BitVec 64} {acc : AccessDescriptor} {c : Cfg} {size : Int}
    {ad : AddressDescriptor}
    (hk : acc.acctype = .AccessType_DCZero)
    (scope : DcScope (bumpState 1677 s) va acc c)
    (hmte : featureAt s.regs .FEAT_MTE2 = false)
    (ram : Cycle.DataMemoryBacked (bumpState 1677 s))
    (htlb : Register.__tlb_enabled.get s.regs = false)
    (hrme : featureAt s.regs .FEAT_RME = false)
    (hreg : runVal (TranslationRegime EL0) (bumpState 1677 s) = some .Regime_EL20)
    (hmde : _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s.regs) = 0#1)
    (hhde : _get_EDSCR_Type_HDE (Register._EDSCR.get s.regs) = 0#1)
    (tr : AArch64_TranslateAddress va acc true size (bumpState 1677 s) = .ok ad u)
    (fault : IsFault ad = true)
    (phase : CycleExecReady s) (lcfg : EntryLivenessConfig s.regs)
    (noTme : featureAt s.regs .FEAT_TME = false) (noNv2 : featureAt s.regs .FEAT_NV2 = false)
    (shape : TranslationFaultShape ad.fault)
    (data : (ad.fault.access.acctype == .AccessType_IFETCH) = false)
    (abort : AArch64_Abort (if ad.fault.statuscode == Fault.Fault_Debug then va else regval)
      ad.fault u = .error (.User (.Error_ExceptionTaken ())) t) :
    AArch64_DataMemZero regval va acc size s = .error (.User (.Error_ExceptionTaken ())) t ∧
      t.mem = u.mem ∧
      EventsPrefix s t ∧ NoSveData s t ∧ dataVATraceV3 (eventDelta s t) = [] := by
  obtain ⟨hregs, hreads⟩ := cache_walk_regs_and_reads scope tr
  have hDmz := IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.UserDcZva.ZeroDataAbort.zero_data_abort_of_walk hmte tr fault abort
  have hMem : t.mem = u.mem := by
    have huserB : Debug.UserCtx u := by
      have h := phase.1.user
      exact ⟨hregs.symm ▸ h.el0, hregs.symm ▸ h.aarch64, hregs.symm ▸ h.noAArch32Above,
        hregs.symm ▸ h.securityEncoding, hregs.symm ▸ h.aa64el0, hregs.symm ▸ h.pmuCounters⟩
    obtain ⟨_, mid, ⟨rec, _, _, rfl⟩, same, hEq⟩ :=
      IsaWitness.Std.Exception.dataAbort_handoff_with_record
        (if ad.fault.statuscode == Fault.Fault_Debug then va else regval)
        ad.fault u huserB shape data (hregs.symm ▸ noNv2) (hregs.symm ▸ lcfg.2.2.2.2.2.1)
    let entry : State := { mid with events := mid.events.push (.takeException (some ad.fault)) }
    have hte : take_exception (some ad.fault) mid = .ok () entry := rfl
    have hregsE : entry.regs = s.regs := same.1.trans hregs
    let tel := abortTarget (el2Enabled u).1 ((Register.HCR_EL2.get u.regs).getLsbD 27) false
    have ht12 : tel = 1#2 ∨ (tel = 2#2 ∧ SimdAccess.el2At s.regs = true) := by
      have h1 := IsaWitness.Std.Mem.el2_run s.regs phase.1.user.noAArch32Above
        phase.1.user.aa64el0 s rfl
      have h2 := IsaWitness.Std.Regime.el2Enabled_run s
      rw [h1] at h2
      have hel2x : (el2Enabled s).1 = SimdAccess.el2At s.regs :=
        (EStateM.Result.ok.inj h2).1.symm
      have heq : (el2Enabled u).1 = (el2Enabled s).1 :=
        el2Enabled_congr s u hregs phase.1.user.noAArch32Above.2.2
      unfold tel abortTarget
      cases hEn : (el2Enabled u).1
      · left; cases (Register.HCR_EL2.get u.regs).getLsbD 27 <;> rfl
      · cases (Register.HCR_EL2.get u.regs).getLsbD 27
        · left; rfl
        · right; exact ⟨rfl, by rw [← hel2x, ← heq, hEn]⟩
    have hctx := IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.S3DcVa.Receipts.entryCtx_of_regs
      phase.1.user phase.1.off phase.2.1 noTme hregsE tel ht12
    have hquiet := IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.S3DcVa.Receipts.catchQuiet_of_off phase.1.off hregsE
    have hTake : AArch64_TakeException tel rec u.regs._PC 0 entry =
        .error (.User (.Error_ExceptionTaken ())) t := by
      rw [hEq] at abort
      simpa only [bind, EStateM.bind, hte] using abort
    obtain ⟨_, _, _, _, _, _, _, _, _, hmem, _⟩ :=
      ((Iesb.takeException_observed tel rec u.regs._PC 0 entry hctx hquiet).2
        (.Error_ExceptionTaken ()) t hTake).2
    exact hmem.trans same.2.1
  obtain ⟨pref, walk⟩ :=
    IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.WalkV3.Address.translateAddress_walkEventV3
      va acc true size scope.el0 (bumpState 1677 s) u ad htlb hrme hreg hmde hhde tr
  have hnf : (accessOf acc true).fetch = false := by unfold accessOf; rw [hk]; rfl
  have hW := nonfetch_quiet_walk
    (fun d hd => ram.walkBacked va c scope.cfg (accessOf acc true) hnf d hd 0 (by decide))
    pref walk hreads
  have hA := IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.UserDcZva.CacheAbortQuiet.dataAbort_noDataV3 phase lcfg noTme noNv2 hregs shape data abort
  have hB : EventsPrefix s (bumpState 1677 s) ∧ NoSveData s (bumpState 1677 s) ∧
      dataVATraceV3 (eventDelta s (bumpState 1677 s)) = [] :=
    IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.NoDataV3.noDataV3_of_events_eq rfl
  exact ⟨hDmz, hMem,
    IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.NoDataV3.noDataV3_trans hB
      (IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.NoDataV3.noDataV3_trans hW hA)⟩

/-- **D1197 `CacheMaintenanceTyped` (Row 165)**: returning DC/IC by-VA maintenance operation
(`CreateAccDescDC`/`CreateAccDescIC` + `AArch64_TranslateAddress` + event-quiet `tail`) produces
`EventsPrefix s t ∧ NoSveData s t ∧ dataVATraceV3 (eventDelta s t) = []`, discharging both the
constructor facts (via `DcTranslate.dcConstruct_run`) and translation read inclusion (via
`cache_walk_update_logged`) directly down to the Sail model. -/
theorem cacheMaint_typed_closed
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [IsaWitness.ModelIface.Step.StepFacts]
    {s t : State} {k : AccessType} {cr : CacheRecord} {va : BitVec 64}
    {size : Int} {c : Cfg} {tail : AddressDescriptor → SailM Unit}
    (hk : k = .AccessType_DC ∨ k = .AccessType_IC)
    (h0 : s.regs.PSTATE.EL = EL0) (h32 : noAArch32Above s.regs)
    (h64 : featureAt s.regs .FEAT_AA64EL0 = true) (hv : SecurityEncodingValid s.regs)
    (hn : s.regs.PSTATE.nRW = 0#1) (hEl3 : haveEL s.regs EL3 = true)
    (hNs : _get_SCR_EL3_Type_NS (Register.SCR_EL3.get s.regs) = 1#1)
    (ram : Cycle.DataMemoryBacked s) (hcfg : cfgAt s va = some c)
    (htlb : Register.__tlb_enabled.get s.regs = false)
    (hrme : featureAt s.regs .FEAT_RME = false)
    (hreg : ∀ u, u.regs = s.regs → runVal (TranslationRegime EL0) u = some .Regime_EL20)
    (hmde : _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s.regs) = 0#1)
    (hhde : _get_EDSCR_Type_HDE (Register._EDSCR.get s.regs) = 0#1)
    (hScope : ∀ acc u, u.regs = s.regs → u.mem = s.mem →
      acc.el = EL0 → acc.ss = .SS_NonSecure → DcKind acc →
      acc.transactional = false → acc.nonfault = false → acc.firstfault = false →
      acc.ls64 = false → acc.tagaccess = false → acc.a32lsmd = false →
      DcScope u va acc c)
    (hTail : ∀ ad m, tail ad m = .ok () t → t.events = m.events)
    (hr : (cacheTranslate k cr va size >>= tail) s = .ok () t) :
    EventsPrefix s t ∧ NoSveData s t ∧ dataVATraceV3 (eventDelta s t) = [] := by
  let hDc : IsaWitness.ModelIface.Arch.S3DcTranslate.Facts := inferInstance
  obtain ⟨⟨accDC, tDC, hDC, hrDC, hmDC, _, helDC, hssDC, hkDC, htrDC, hnfDC, hffDC, hlsDC,
      htgDC, ha32DC⟩,
    ⟨accIC, tIC, hIC, hrIC, hmIC, _, helIC, hssIC, hkIC, htrIC, hnfIC, hffIC, hlsIC,
      htgIC, ha32IC⟩⟩ :=
    hDc.dcConstruct_run cr h0 h32 h64 hv hn hrme hEl3 hNs
  have hBind : ∀ {α β : Type} {x : SailM α} {f : α → SailM β} {s0 t0 : State} {b : β},
      (x >>= f) s0 = .ok b t0 → ∃ a u0, x s0 = .ok a u0 ∧ f a u0 = .ok b t0 := by
    intro α β x f s0 t0 b h
    change EStateM.bind x f s0 = .ok b t0 at h
    cases ox : x s0 with
    | error _ _ => simp [EStateM.bind, ox] at h
    | ok a u0 => simp [EStateM.bind, ox] at h; exact ⟨a, u0, rfl, h⟩
  obtain ⟨ad, m, htr, htl⟩ := hBind hr
  obtain ⟨acc, u1, hnew, hta⟩ := hBind htr
  obtain ⟨a, u0, hn0, hp0⟩ := hBind hnew
  simp only [Pure.pure, EStateM.pure] at hp0
  obtain ⟨_, rfl⟩ := EStateM.Result.ok.inj hp0
  have hfr := IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.CycleSysFrames.F03.sysFrame_newAccDesc k s a u0 hn0
  have hev : u0.events = s.events := congrArg (fun p => p.2.2.1) hfr
  have hres : DcScope u0 va acc c ∧ (accessOf acc true).fetch = false ∧
      u0.regs = s.regs ∧ u0.mem = s.mem := by
    rcases hk with rfl | rfl
    · have heq : CreateAccDescDC cr s = .ok acc u0 := hnew
      rw [hDC] at heq
      obtain ⟨rfl, rfl⟩ := EStateM.Result.ok.inj heq
      have hnf : (accessOf accDC true).fetch = false := by
        unfold accessOf
        rcases hkDC.2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> rfl
      exact ⟨hScope _ _ hrDC hmDC helDC hssDC hkDC htrDC hnfDC hffDC hlsDC htgDC ha32DC,
        hnf, hrDC, hmDC⟩
    · have heq : CreateAccDescIC cr s = .ok acc u0 := hnew
      rw [hIC] at heq
      obtain ⟨rfl, rfl⟩ := EStateM.Result.ok.inj heq
      have hnf : (accessOf accIC true).fetch = false := by
        unfold accessOf
        rcases hkIC.2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> rfl
      exact ⟨hScope _ _ hrIC hmIC helIC hssIC hkIC htrIC hnfIC hffIC hlsIC htgIC ha32IC,
        hnf, hrIC, hmIC⟩
  obtain ⟨sc, hnf, hr1, hm1⟩ := hres
  obtain ⟨_, hreads⟩ := cache_walk_regs_and_reads sc hta
  obtain ⟨pref, walk⟩ :=
    IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.WalkV3.Address.translateAddress_walkEventV3
      va acc true size sc.el0 u0 m ad
      (hr1.symm ▸ htlb) (hr1.symm ▸ hrme) (hreg u0 hr1)
      (hr1.symm ▸ hmde) (hr1.symm ▸ hhde) hta
  have hbacked : ∀ d ∈ (translate c (memOf u0) (accessOf acc true) va).reads,
      Cycle.BackedRam u0 d := by
    intro d hd
    have hmo : memOf u0 = memOf s := by unfold memOf; rw [hm1]
    rw [hmo] at hd
    have hb := ram.walkBacked va c hcfg (accessOf acc true) hnf d hd 0 (by decide)
    simpa [Cycle.BackedRam, hm1] using hb
  have hq := nonfetch_quiet_walk hbacked pref walk hreads
  have h1 := IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.NoDataV3.noDataV3_trans
    (IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.NoDataV3.noDataV3_of_events_eq hev) hq
  exact IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.NoDataV3.noDataV3_trans h1
    (IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.NoDataV3.noDataV3_of_events_eq (hTail ad m htl))

end IsaWitness.Release.Export.UserDcZvaClosed
