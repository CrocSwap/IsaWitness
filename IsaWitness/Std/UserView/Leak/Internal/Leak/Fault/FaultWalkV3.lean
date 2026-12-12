/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.DataWalk
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.DataAbortEvents
import IsaWitness.Std.Arch.Debug.Internal.Config
import IsaWitness.Std.UserView.Fetch.Internal.FetchDebugQueries
import IsaWitness.Std.Arch.Translate.Internal.Facts
import IsaWitness.Std.Arch.Exception.Feat
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleExplicitV2
import all IsaWitness.Std.Arch.Translate.Defs.Run
import IsaWitness.Std.Arch.Fetch.FetchTransport
import all IsaWitness.Std.Arch.Translate.Defs.L2.S1Top
import all IsaWitness.Std.Arch.Translate.Defs.L2.Loop
import IsaWitness.Std.Arch.Translate.Internal.L2.Igp
import all IsaWitness.Std.Arch.Translate.Defs.Run

public import IsaWitness.Std.UserView.Leak.Internal.Leak.SveWalkAddress
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleExplicitV3Compat
import all IsaWitness.Std.UserView.Leak.Internal.Leak.WalkEventV3
import all IsaWitness.Std.UserView.Leak.Internal.Leak.DataVATraceV3
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
namespace IsaWitness.Std.Leak
set_option autoImplicit false
set_option maxHeartbeats 800000

private theorem quiet {es : List Event} (he : ∀ e ∈ es, WalkEventV3 e)
    (off : ∀ e ∈ es, ∀ pa n va k tag, e = .memRead pa n va k tag → pa >>> 16 ≠ GIC_BASE.toNat) :
    dataVATraceV3 es = [] := by
  induction es with
  | nil => exact dataVATraceV3_nil
  | cons e es ih =>
    have h : dataVATraceV3 [e] = [] := by
      rcases he e List.mem_cons_self with g | h
      · cases e with
        | memRead pa n va k tag => exact (off _ List.mem_cons_self pa n va k tag rfl g).elim
        | _ => cases g
      · exact h
    change dataVATraceV3 ([e] ++ es) = []
    rw [dataVATraceV3_append, h, List.nil_append]
    exact ih (fun x hx => he x (List.mem_cons_of_mem _ hx)) (fun x hx => off x (List.mem_cons_of_mem _ hx))

/-- A data translation contributes no explicit data bytes, whether the
returned descriptor carries a fault or a physical address. -/
private theorem data_walkV3 {s u : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope s va acc c) (htlb : Register.__tlb_enabled.get s.regs = false)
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
    Exception.translateAddress_with_fault_shape scope al n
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
public theorem fault_walkV3 {W : Footprint} {sX s x u t : State} {va : BitVec 64}
    {acc : AccessDescriptor} {c : Cfg} (inv : ExecInvW W sX s)
    (scope : InScope s va acc c) (host : c.regime = .Regime_EL20)
    (data : (acc.acctype == .AccessType_IFETCH) = false)
    (fr : Frame s x) {al : Bool} {n : Int} {ad : AddressDescriptor}
    (tr : AArch64_TranslateAddress va acc al n x = .ok ad u) (fault : IsFault ad = true)
    (ab : AArch64_Abort va ad.fault u = .error (.User (.Error_ExceptionTaken ())) t) :
    EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [] ∧
    ∃ alt ∈ (translate c (memOf s) (accessOf acc al) va).alts, t.mem = applyUpdate c.ee s.mem alt.update := by
  have off := ((cycleExecReady_iff s).1 (execW_iff.1 (execInv_iff.1 (execInvW_iff.1 inv).1).1).1).1.off
  have hde := Decode.CacheQuery.hdeZero_of_off s off
  have raw := Debug.edscrHaltFields (Register._EDSCR.get s.regs) (BitVec.slice (Register.MDCCSR_EL0.get s.regs) 29 2)
  have scopeX := inScope_same_regs_mem scope fr.1 fr.2.1
  obtain ⟨_, f⟩ := cfgAt_facts scopeX.cfg
  have hrme : featureAt x.regs .FEAT_RME = false := by
    have h := f.rme
    unfold runVal HaveRME at h
    rw [Exception.isFeatureImplemented_run] at h
    simpa using h
  obtain ⟨p, z, regs, ⟨alt, hm, mem⟩, shape⟩ := data_walkV3 scopeX f.tlb hrme (by rw [← host]; exact f.regime)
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
end IsaWitness.Std.Leak
