module
public import IsaWitness.Std.Cycle.Proof.CacheQuietWalk
public import IsaWitness.Std.Cycle.Proof.EntryNoDataV3
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.DataAbortEvents
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
namespace IsaWitness.Std.Leak
set_option autoImplicit false

public theorem cache_abort_quiet {W : Footprint} {sX s x u t : State} {va : BitVec 64}
    {acc : AccessDescriptor} {c : Cfg} {size : Int} {ad : AddressDescriptor}
    (gap : GapCtx W sX) (inv : ExecInvW W sX s)
    (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20)
    (scope : DcScope s va acc c) (fr : Frame s x)
    (tr : AArch64_TranslateAddress va acc true size x = .ok ad u) (fault : IsFault ad = true)
    (abort : AArch64_Abort va ad.fault u = .error (.User (.Error_ExceptionTaken ())) t) :
    (EventsPrefix s t ∧ NoSveData s t ∧ dataVATraceV3 (eventDelta s t) = []) ∧
      t.mem = u.mem ∧ t.events = u.events.push (.takeException (some ad.fault)) := by
  obtain ⟨p, n, d, regs, shape⟩ := cache_quiet_walk gap inv host scope fr.1 fr.2.1 tr
  obtain ⟨fields, accEq⟩ := shape fault
  obtain ⟨log, mem⟩ := dataAbort_log inv va acc scope.kind.nonfetch ad.fault u t fields accEq regs abort
  have tail : t.events.toList = u.events.toList ++ [.takeException (some ad.fault)] := by
    rw [log, Array.toList_push]
  have nil : dataVATraceV3 (eventDelta u t) = [] := by rw [eventDelta_of_append tail]; rfl
  exact ⟨noDataV3_trans (noDataV3_of_events_eq fr.2.2.1)
    (noDataV3_trans ⟨p,n,d⟩ ⟨EventsPrefix.of_append tail, noSveData_of_traceNilV3 nil, nil⟩), mem, log⟩

end IsaWitness.Std.Leak
