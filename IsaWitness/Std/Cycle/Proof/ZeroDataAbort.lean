module
public import IsaWitness.Std.Cycle.Proof.CacheQuietWalk
public import IsaWitness.Std.Cycle.Proof.EntryNoDataV3
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.DataAbortEvents
public import IsaWitness.Std.Cycle.Proof.DcVa.DcZeroScope
import all IsaWitness.Std.Model.Regime
open IsaWitness.Std.Regime
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
namespace IsaWitness.Std.Leak
set_option autoImplicit false

set_option maxHeartbeats 1000000
private theorem stopBind {α β : Type} {x : SailM α} {k : α → SailM β} {s t : State}
    {e : Sail.Error exception} (h : x s = .error e t) : (x >>= k) s = .error e t := by
  show EStateM.bind x k s = _
  simp only [EStateM.bind, h]

public theorem zero_data_abort {W : Footprint} {sX s u t : State} {va regval : BitVec 64}
    {acc : AccessDescriptor} {size : Int} {ad : AddressDescriptor}
    (gap : GapCtx W sX) (inv : ExecInvW W sX s)
    (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20)
    (desc : DcVa.DcZeroDesc s.regs acc)
    (tr : AArch64_TranslateAddress va acc true size (bumpState 1677 s) = .ok ad u) (fault : IsFault ad = true)
    (abort : AArch64_Abort (if ad.fault.statuscode == Fault.Fault_Debug then va else regval) ad.fault u = .error (.User (.Error_ExceptionTaken ())) t) :
    AArch64_DataMemZero regval va acc size s = .error (.User (.Error_ExceptionTaken ())) t ∧
    (EventsPrefix s t ∧ NoSveData s t ∧ dataVATraceV3 (eventDelta s t) = []) ∧
      t.mem = u.mem ∧ t.events = u.events.push (.takeException (some ad.fault)) := by
  let x := bumpState 1677 s
  obtain ⟨c, scope, _⟩ := DcVa.dcZero_scope gap inv va acc desc
  have fr : Frame s x := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have mte : HaveMTE2Ext () x = .ok false x := by
    rw [HaveMTE2Ext, feature_run, show x.regs = s.regs from rfl, (zero_controls gap inv host).2.2.2.2.2.1]
  have debug : IsDebugException ad.fault u = .ok (ad.fault.statuscode == Fault.Fault_Debug) u := by
    have ne : (ad.fault.statuscode != Fault.Fault_None) = true := fault
    unfold IsDebugException
    simp only [ArmFull.assert, PreSail.assert, ne, ↓reduceIte, pure_bind]
    rfl
  constructor
  · unfold AArch64_DataMemZero
    refine (bind_okS (s' := x) rfl).trans ?_
    refine (bind_okS (a := false) (s' := x) ?_).trans ?_
    · rw [bind_okS mte]; rfl
    simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
    refine (bind_okS (a := false) (s' := x) ?_).trans ?_
    · rw [bind_okS mte]; rfl
    simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
    rw [bind_okS tr]
    rw [ite_eq_left fault]
    refine stopBind ?_
    rw [bind_okS debug]
    cases h : (ad.fault.statuscode == Fault.Fault_Debug) <;> simpa only [h, Bool.false_eq_true, ↓reduceIte] using abort
  obtain ⟨p, n, d, regs, shape⟩ := cache_quiet_walk gap inv host scope fr.1 fr.2.1 tr
  obtain ⟨fields, accEq⟩ := shape fault
  obtain ⟨log, mem⟩ := dataAbort_log inv _ acc scope.kind.nonfetch ad.fault u t fields accEq regs abort
  have tail : t.events.toList = u.events.toList ++ [.takeException (some ad.fault)] := by
    rw [log, Array.toList_push]
  have nil : dataVATraceV3 (eventDelta u t) = [] := by rw [eventDelta_of_append tail]; rfl
  exact ⟨noDataV3_trans (noDataV3_of_events_eq fr.2.2.1)
    (noDataV3_trans ⟨p,n,d⟩ ⟨EventsPrefix.of_append tail, noSveData_of_traceNilV3 nil, nil⟩), mem, log⟩

end IsaWitness.Std.Leak
