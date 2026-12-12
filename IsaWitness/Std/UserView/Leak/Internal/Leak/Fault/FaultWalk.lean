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
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
namespace IsaWitness.Std.Leak
set_option autoImplicit false
set_option maxHeartbeats 800000

/-- A translation fault contributes no data events. Its only possible memory effect
is the faulting walk's own leaf update. The statement starts after any completed
bytes of the same call, and allows a frame of oracle choices before translation. -/
public theorem fault_walk {W : Footprint} {sX s x u t : State} {va : BitVec 64}
    {acc : AccessDescriptor} {c : Cfg} (inv : ExecInvW W sX s)
    (scope : InScope s va acc c) (host : c.regime = .Regime_EL20)
    (data : (acc.acctype == .AccessType_IFETCH) = false)
    (fr : Frame s x) {al : Bool} {n : Int} {ad : AddressDescriptor}
    (tr : AArch64_TranslateAddress va acc al n x = .ok ad u) (fault : IsFault ad = true)
    (ab : AArch64_Abort va ad.fault u = .error (.User (.Error_ExceptionTaken ())) t) :
    EventsPrefix s t ∧ dataVATraceV2 (eventDelta s t) = [] ∧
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
  obtain ⟨p, z, regs, ⟨alt, hm, mem⟩, shape⟩ := data_walk scopeX f.tlb hrme (by rw [← host]; exact f.regime)
    (by rw [fr.1]; exact off.mdscr.2) (by rw [fr.1]; exact raw.1.symm.trans hde) data tr
  obtain ⟨hs, ha⟩ := shape fault
  obtain ⟨log, mt⟩ := dataAbort_log inv va acc data ad.fault u t hs ha (regs.trans fr.1) ab
  have tail : t.events.toList = u.events.toList ++ [.takeException (some ad.fault)] := by rw [log, Array.toList_push]
  have q := EventsPrefix.of_append tail
  have sx := EventsPrefix.of_eq fr.2.2.1
  refine ⟨sx.trans (p.trans q), ?_, alt, ?_, ?_⟩
  · rw [EventsPrefix.eventDelta_append sx (p.trans q), EventsPrefix.eventDelta_append p q,
      dataVATraceV2_append, dataVATraceV2_append, z, eventDelta_of_append tail]
    have nil : eventDelta s x = [] := eventDelta_of_append (by rw [fr.2.2.1, List.append_nil])
    rw [nil]
    rfl
  · have eq : memOf x = memOf s := by unfold memOf; rw [fr.2.1]
    rwa [eq] at hm
  · rw [mt, mem, fr.2.1]
end IsaWitness.Std.Leak
