/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.UserDcZva.CacheQuietWalk
public import IsaWitness.ModelIface.Step.Cycle.Internal.L4.EntryNoDataV3
public import IsaWitness.ModelIface.Step.Cycle.Internal.S3DataAbort
public import IsaWitness.ModelIface.Step.Cycle.Internal.S3DcVa.Receipts
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.WalkV3.Address

/-! # D378/A26/D1167: `CacheAbortQuiet` — faulting cache walk + AArch64_Abort (Row 157) -/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate IsaWitness.Std.Exception
open IsaWitness.Std.Regime IsaWitness.Std.UserView.Decode
open IsaWitness.ModelIface.Step.Leak.L3A
open IsaWitness.ModelIface.Step.Cycle.L3A IsaWitness.ModelIface.Step.Cycle.L4

namespace IsaWitness.Std.Leak
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [IsaWitness.ModelIface.Step.StepFacts]

private theorem push_takeExc_noDataV3 (s : State) (f : Option FaultRecord) :
    let e := { s with events := s.events.push (.takeException f) }
    EventsPrefix s e ∧ NoSveData s e ∧ dataVATraceV3 (eventDelta s e) = [] := by
  intro e
  have happ : e.events.toList = s.events.toList ++ [.takeException f] := Array.toList_push ..
  have hpref : EventsPrefix s e := ⟨[.takeException f], happ⟩
  have hdel : eventDelta s e = [.takeException f] := by
    have hsz : e.events.size = s.events.size + 1 := by simp [e]
    simp [eventDelta, Array.toList_extract, happ, hsz]
  refine ⟨hpref, ?_, ?_⟩
  · intro ev hev
    rw [hdel] at hev
    rcases List.mem_singleton.mp hev with rfl
    rfl
  · rw [hdel]; rfl

/-- Any `AArch64_Abort` from a faulting data/cache translation under typed EL0 controls
produces `EventsPrefix`, `NoSveData`, and empty `dataVATraceV3`. -/
theorem dataAbort_noDataV3
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]
    {x u t : State} {va : BitVec 64} {fault : FaultRecord} {e : exception}
    (phase : CycleExecReady x) (lcfg : EntryLivenessConfig x.regs)
    (noTme : featureAt x.regs .FEAT_TME = false)
    (noNv2 : featureAt x.regs .FEAT_NV2 = false)
    (hregs : u.regs = x.regs)
    (shape : TranslationFaultShape fault)
    (data : (fault.access.acctype == .AccessType_IFETCH) = false)
    (hAbort : AArch64_Abort va fault u = .error (.User e) t) :
    EventsPrefix u t ∧ NoSveData u t ∧ dataVATraceV3 (eventDelta u t) = [] := by
  have huserB : Debug.UserCtx u := by
    have h := phase.1.user
    exact ⟨hregs.symm ▸ h.el0, hregs.symm ▸ h.aarch64, hregs.symm ▸ h.noAArch32Above,
      hregs.symm ▸ h.securityEncoding, hregs.symm ▸ h.aa64el0, hregs.symm ▸ h.pmuCounters⟩
  obtain ⟨action, mid, ⟨rec, htype, hpav, rfl⟩, same, hEq⟩ :=
    dataAbort_handoff_with_record va fault u huserB shape data
      (hregs.symm ▸ noNv2) (hregs.symm ▸ lcfg.2.2.2.2.2.1)
  let entry : State := { mid with events := mid.events.push (.takeException (some fault)) }
  have hte : take_exception (some fault) mid = .ok () entry := rfl
  have hregsE : entry.regs = x.regs := same.1.trans hregs
  let tel := abortTarget (el2Enabled u).1 ((Register.HCR_EL2.get u.regs).getLsbD 27) false
  have ht12 : tel = 1#2 ∨ (tel = 2#2 ∧ SimdAccess.el2At x.regs = true) := by
    have h1 := IsaWitness.Std.Mem.el2_run x.regs phase.1.user.noAArch32Above
      phase.1.user.aa64el0 x rfl
    have h2 := el2Enabled_run x
    rw [h1] at h2
    have hel2x : (el2Enabled x).1 = SimdAccess.el2At x.regs := (EStateM.Result.ok.inj h2).1.symm
    have heq : (el2Enabled u).1 = (el2Enabled x).1 :=
      el2Enabled_congr x u hregs phase.1.user.noAArch32Above.2.2
    unfold tel abortTarget
    cases hEn : (el2Enabled u).1
    · left; cases (Register.HCR_EL2.get u.regs).getLsbD 27 <;> rfl
    · cases (Register.HCR_EL2.get u.regs).getLsbD 27
      · left; rfl
      · right; exact ⟨rfl, by rw [← hel2x, ← heq, hEn]⟩
  have hctx := IsaWitness.ModelIface.Step.S3DcVa.entryCtx_of_regs
    phase.1.user phase.1.off phase.2.1 noTme hregsE tel ht12
  have hquiet := IsaWitness.ModelIface.Step.S3DcVa.catchQuiet_of_off phase.1.off hregsE
  have hTake : AArch64_TakeException tel rec u.regs._PC 0 entry = .error (.User e) t := by
    rw [hEq] at hAbort
    simpa only [bind, EStateM.bind, hte] using hAbort
  have h1 := noDataV3_of_events_eq same.2.2.2
  have h2 := push_takeExc_noDataV3 mid (some fault)
  have h3 := takeException_noDataV3 hctx hquiet hTake
  exact noDataV3_trans (noDataV3_trans h1 h2) h3

/-- **D1167 `CacheAbortQuiet` (Row 157)**: a faulting DC/IC cache translation
(`AArch64_TranslateAddress`) followed by actual `AArch64_Abort va ad.fault` under typed EL0
controls produces `EventsPrefix x t`, `NoSveData x t`, and empty `dataVATraceV3 (eventDelta x t)`,
with no assumed entry context or abort event log. -/
theorem cache_abort_quiet
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]
    {x u t : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg} {size : Int}
    {ad : AddressDescriptor} {e : exception}
    (hk : acc.acctype = .AccessType_DC ∨ acc.acctype = .AccessType_IC)
    (el0 : acc.el = EL0)
    (ram : Cycle.DataMemoryBacked x) (hcfg : cfgAt x va = some c)
    (htlb : Register.__tlb_enabled.get x.regs = false)
    (hrme : featureAt x.regs .FEAT_RME = false)
    (hreg : runVal (TranslationRegime EL0) x = some .Regime_EL20)
    (hmde : _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get x.regs) = 0#1)
    (hhde : _get_EDSCR_Type_HDE (Register._EDSCR.get x.regs) = 0#1)
    (tr : AArch64_TranslateAddress va acc true size x = .ok ad u)
    (hregs : u.regs = x.regs)
    (reads : ∀ pa len v k tag, Event.memRead pa len v k tag ∈ eventDelta x u →
      pa ∈ (translate c (memOf x) (accessOf acc true) va).reads)
    (phase : CycleExecReady x) (lcfg : EntryLivenessConfig x.regs)
    (noTme : featureAt x.regs .FEAT_TME = false)
    (noNv2 : featureAt x.regs .FEAT_NV2 = false)
    (shape : TranslationFaultShape ad.fault)
    (data : (ad.fault.access.acctype == .AccessType_IFETCH) = false)
    (hAbort : AArch64_Abort va ad.fault u = .error (.User e) t) :
    EventsPrefix x t ∧ NoSveData x t ∧ dataVATraceV3 (eventDelta x t) = [] := by
  obtain ⟨pref, walk⟩ :=
    translateAddress_walkEventV3 va acc true size el0 x u ad htlb hrme hreg hmde hhde tr
  exact noDataV3_trans
    (cache_quiet_walk hk ram hcfg pref walk reads)
    (dataAbort_noDataV3 phase lcfg noTme noNv2 hregs shape data hAbort)

end IsaWitness.Std.Leak
