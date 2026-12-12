/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.Sve.S3ByteTrace
import all IsaWitness.Std.Cycle.Proof.Sve.S3ByteWalkTrace
import all IsaWitness.Std.Cycle.Proof.Sve.S3ByteCalls
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.WalkReads
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleWalkTranslate
public import IsaWitness.Std.Arch.Exception.Internal.TranslateFault
import all IsaWitness.Std.Arch.Translate.Internal.PropsWalk
import all IsaWitness.Std.Kit.Translate.Internal.Spec
import all IsaWitness.Std.Arch.Translate.Internal.Props
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Walk.Translate
import all IsaWitness.Std.Arch.Translate.Defs.L2.Loop
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.WalkReads
import all IsaWitness.Std.Arch.Translate.Defs.L2.S1Top
import IsaWitness.Std.Arch.Translate.Internal.L2.Igp
import all IsaWitness.Std.Arch.Translate.Defs.Run
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.DataWalk
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.DataAbortEvents
import IsaWitness.Std.Arch.Debug.Internal.Config
import IsaWitness.Std.UserView.Fetch.Internal.FetchDebugQueries
import IsaWitness.Std.Arch.Translate.Internal.Facts
import IsaWitness.Std.Arch.Exception.Feat
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleExplicitV2
import IsaWitness.Std.Arch.Fetch.FetchTransport
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.FaultWalk
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.AbortTerminal
public import IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryStoreTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryLoadTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadData
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Mem.Store IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
namespace IsaWitness.Std.Leak.Sve
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The actual walk's reads, including a leaf reread for a faulting update, are backed
by the descriptor bytes in scope. No quantification over unrelated registers. -/
private theorem walk_no_gic {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    (scope : InScopeV2 s va acc c) (al : Bool) {alt : Alt} {es : List Event}
    (hmem : alt ∈ (translate c (memOf s) (accessOf acc al) va).alts)
    (accesses : memAccesses es = accessesOf (translate c (memOf s) (accessOf acc al) va) alt.update) :
    ∀ e ∈ es, ∀ pa n v k tag, e = .memRead pa n v k tag → pa >>> 16 ≠ GIC_BASE.toNat := by
  rintro _ hm pa n v k tag rfl
  have read : (false, pa, n) ∈ memAccesses es :=
    List.mem_filterMap.mpr ⟨_, hm, rfl⟩
  rw [accesses] at read
  unfold accessesOf at read
  rw [List.mem_append] at read
  have addr : pa ∈ (translate c (memOf s) (accessOf acc al) va).reads := by
    rcases read with h | h
    · obtain ⟨a, ha, eq⟩ := List.mem_map.mp h
      cases eq
      exact ha
    · cases hu : alt.update with
      | none => rw [hu] at h; cases h
      | some u =>
        have hit := (updateIsFlags _ _ _ _ _ _ hmem hu).2.1
        simp only [hu, List.mem_cons, List.not_mem_nil, Prod.mk.injEq, Bool.false_eq_true,
          false_and, or_false, true_and] at h
        exact h.1.symm ▸ hit
  rw [reads_aligned] at addr
  exact (scope.descMem pa addr 0 (by decide)).2.1

/-- A data translation contributes no explicit data bytes, whether the
returned descriptor carries a fault or a physical address. -/
public theorem data_walk {s u : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    (scope : InScopeV2 s va acc c) (htlb : Register.__tlb_enabled.get s.regs = false)
    (hrme : featureAt s.regs .FEAT_RME = false)
    (hreg : runVal (TranslationRegime EL0) s = some .Regime_EL20)
    (hmde : _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s.regs) = 0#1)
    (hhde : _get_EDSCR_Type_HDE (Register._EDSCR.get s.regs) = 0#1)
    (data : (acc.acctype == .AccessType_IFETCH) = false)
    {al : Bool} {n : Int} {ad : AddressDescriptor}
    (h : AArch64_TranslateAddress va acc al n s = .ok ad u) :
    EventsPrefix s u ∧ dataVATraceV3 (eventDelta s u) = [] ∧ u.regs = s.regs ∧
    (∃ alt ∈ (translate c (memOf s) (accessOf acc al) va).alts, u.mem = applyUpdate c.ee s.mem alt.update) ∧
    (IsFault ad = true → Exception.TranslationFaultShape ad.fault ∧ ad.fault.access = acc) := by
  obtain ⟨a, t, eqn, alt, hm, es, _, frame, accesses, shape⟩ :=
    Exception.translateAddress_with_fault_shapeV2 scope al n
  rw [h] at eqn
  cases eqn
  have base : leafBase acc (translate c (memOf s) (accessOf acc al) va) s = s := by
    unfold leafBase
    split
    · exact regsAt_data data _ _
    · rfl
  rw [base] at frame
  have ⟨pref, non⟩ := translateAddress_walkEventV3 va acc al n scope.el0 s u ad
    htlb hrme hreg hmde hhde h
  refine ⟨pref, ?_, frame.1, ⟨alt, hm, frame.2.1⟩, shape⟩
  rw [eventDelta_of_append frame.2.2.1] at non ⊢
  exact quiet non (walk_no_gic scope al hm accesses)

/-- A translation fault contributes no data events. Its only possible memory effect
is the faulting walk's own leaf update. The statement starts after any completed
bytes of the same call, and allows a frame of oracle choices before translation. -/
public theorem fault_walk {W : Footprint} {sX s x u t : State} {va : BitVec 64}
    {acc : AccessDescriptor} {c : Cfg} (inv : ExecInvW W sX s)
    (scope : InScopeV2 s va acc c) (host : c.regime = .Regime_EL20)
    (data : (acc.acctype == .AccessType_IFETCH) = false)
    (fr : Frame s x) {al : Bool} {n : Int} {ad : AddressDescriptor}
    (tr : AArch64_TranslateAddress va acc al n x = .ok ad u) (fault : IsFault ad = true)
    (ab : AArch64_Abort va ad.fault u = .error (.User (.Error_ExceptionTaken ())) t) :
    EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [] ∧
    ∃ alt ∈ (translate c (memOf s) (accessOf acc al) va).alts, t.mem = applyUpdate c.ee s.mem alt.update := by
  have off := ((cycleExecReady_iff s).1 (execW_iff.1 (execInv_iff.1 (execInvW_iff.1 inv).1).1).1).1.off
  have hde := Decode.CacheQuery.hdeZero_of_off s off
  have raw := Debug.edscrHaltFields (Register._EDSCR.get s.regs) (BitVec.slice (Register.MDCCSR_EL0.get s.regs) 29 2)
  have scopeX := inScope_same_regs_memV2 scope fr.1 fr.2.1
  obtain ⟨_, f⟩ := cfgAt_facts scopeX.cfg
  have hrme : featureAt x.regs .FEAT_RME = false := by
    have h := f.rme
    unfold runVal HaveRME at h
    rw [Exception.isFeatureImplemented_run] at h
    simpa using h
  obtain ⟨p, z, regs, ⟨alt, hm, mem⟩, shape⟩ := data_walk scopeX f.tlb hrme (by rw [← host]; exact f.regime)
    (by rw [fr.1]; exact off.mdscr.2) (by rw [fr.1]; exact raw.1.symm.trans hde) data tr
  obtain ⟨hs, ha⟩ := shape fault
  obtain ⟨log, mt⟩ := dataAbort_log inv va acc data ad.fault u t hs ha (regs.trans fr.1) ab
  have tail : t.events.toList = u.events.toList ++ [.takeException (some ad.fault)] := by rw [log, Array.toList_push]
  have q := EventsPrefix.of_append tail
  have sx := EventsPrefix.of_eq fr.2.2.1
  refine ⟨sx.trans (p.trans q), ?_, alt, ?_, ?_⟩
  · rw [EventsPrefix.eventDelta_append sx (p.trans q), EventsPrefix.eventDelta_append p q,
      dataVATraceV3_append, dataVATraceV3_append, z, eventDelta_of_append tail]
    have nil : eventDelta s x = [] := eventDelta_of_append (by rw [fr.2.2.1, List.append_nil])
    rw [nil]
    rfl
  · have eq : memOf x = memOf s := by unfold memOf; rw [fr.2.1]
    rwa [eq] at hm
  · rw [mt, mem, fr.2.1]

variable {W : Footprint} {sX s : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Cfg}

/-- The error continuation shared by loads and stores. -/
private theorem abort_terminal (hW : WriteFpOK W) (a64 : sX.regs.PSTATE.nRW = 0#1)
    (inv : ExecInvW W sX s) (scope : InScopeV2 s va acc c) (host : c.regime = .Regime_EL20)
    (kind : DataKind acc.acctype) (al : Bool)
    (faults : ∀ alt ∈ (translate c (memOf s) (accessOf acc al) va).alts,
      ∃ k l, alt.outcome = .fault k l) :
    ∀ x, Frame s x → ∃ ad u,
      AArch64_TranslateAddress va acc al n x = .ok ad u ∧ IsFault ad = true ∧
      ∃ t, AArch64_Abort va ad.fault u = .error (.User (.Error_ExceptionTaken ())) t ∧
        EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [] ∧
        ∃ alt ∈ (translate c (memOf s) (accessOf acc al) va).alts, t.mem = applyUpdate c.ee s.mem alt.update := by
  intro x fr
  have data : (acc.acctype == .AccessType_IFETCH) = false := by
    rcases kind with e | e | e <;> rw [e] <;> rfl
  obtain ⟨ad, u, tr, bad, t, ab, _⟩ := translateData_fault_taken_memV2 (n := n) scope kind al faults
    (readAbort_entryV2 hW a64 inv al scope data) x fr
  exact ⟨ad, u, tr, bad, t, ab, fault_walk inv scope host data fr tr bad ab⟩


/-- A single-quantity plain store aborts before its first data byte. -/
public theorem store_quantity_abort (hW : WriteFpOK W) (a64 : sX.regs.PSTATE.nRW = 0#1)
    (inv : ExecInvW W sX s) (scope : InScopeV2 s va acc c) (host : c.regime = .Regime_EL20)
    (store : StoreAccV2 acc) (memory : MemPremises s)
    (whole : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (quantity : inQuantity16 va n)
    (little : runVal (BigEndian acc.acctype) s = some false) (v : BitVec (n * 8))
    (faults : ∀ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va).alts,
      ∃ k l, alt.outcome = .fault k l) :
    ∃ t, (Mem.Call.write va n acc v).run s = .error (.User (.Error_ExceptionTaken ())) t ∧
      EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [] ∧
      ∃ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va).alts,
        t.mem = applyUpdate c.ee s.mem alt.update := by
  have ht := abort_terminal (n := n) hW a64 inv scope host store.gpr (IsAligned__1 va n) faults
  have res := memSet2_data_quantity_fault_taken_with_terminalV2 (terminal := fun t =>
    EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [] ∧
    ∃ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va).alts, t.mem = applyUpdate c.ee s.mem alt.update)
    scope store memory whole v false width quantity little
    ht
  have wrapper : (Mem.Call.write va n acc v).run s = Mem_set__2 va n acc false false v s := by
    change Mem_set va n acc v s = _
    rw [Mem_set.eq_def]
    simp only [Sail.BitVec.castWidth_eq]
  rw [wrapper]
  exact res

/-- A single-quantity plain load aborts before its first data byte. -/
public theorem read_quantity_abort (hW : WriteFpOK W) (a64 : sX.regs.PSTATE.nRW = 0#1)
    (inv : ExecInvW W sX s) (scope : InScopeV2 s va acc c) (host : c.regime = .Regime_EL20)
    (load : DataLoadAccV2 acc) (memory : MemPremises s)
    (whole : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (quantity : inQuantity16 va n)
    (unordered : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (faults : ∀ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va).alts,
      ∃ k l, alt.outcome = .fault k l) :
    ∃ t, (Mem.Call.read va n acc).run s = .error (.User (.Error_ExceptionTaken ())) t ∧
      EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [] ∧
      ∃ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va).alts,
        t.mem = applyUpdate c.ee s.mem alt.update := by
  have ht := abort_terminal (n := n) hW a64 inv scope host load.data (IsAligned__1 va n) faults
  exact memRead_quantity_fault_taken_with_terminal (terminal := fun t =>
    EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [] ∧
    ∃ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va).alts, t.mem = applyUpdate c.ee s.mem alt.update)
    memory width whole (readAlignmentGuard_of_unorderedV2 scope load memory unordered) quantity ht
end IsaWitness.Std.Leak.Sve
