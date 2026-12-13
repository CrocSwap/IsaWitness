/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Obs.Tlbi
public import IsaWitness.ModelIface.Arch.Obs.Cache
public import IsaWitness.ModelIface.Arch.Obs.Fault

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-!
# Event observation (v2.5)

`Event.obs` projects a model event onto its observable part, dropping the payload fields the model
leaves
oracle-drawn (DRAW-LEAK): TLBI records by operation (`tlbiObs`), cache-maintenance records by scope
(`cacheObs`),
fault records to their outcome fields (`faultObs`). Memory events are kept whole: their access kind
is computed from
access-descriptor fields every producer sets (`AccessDescriptor_to_Access_kind`; the scan finds no
leak). Translation
start / end markers keep only their kind: their access descriptors are collapsed in the scan. TTW
descriptor reads and
hardware AF/DBM updates are memory events with their own access kinds.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.Obs

omit hMF in
/-- The observable part of an event. -/
inductive ObsEvent where
  | barrier (b : Barrier)
  | barrierExt (desc : String)
  | cacheOp (o : CacheObs)
  | tlbi (o : TlbiObs)
  | translationStart
  | translationEnd
  /-- `none` for an exception with no fault record (e.g. SVC). -/
  | takeException (f : Option FaultObs)
  | returnException (pa : BitVec 56)
  | memRead (pa size : Nat) (va : Option Nat) (kind : Access_kind (instArch_armFull).arch_ak) (tag :
      Bool)
  | memWrite (pa size : Nat) (va : Option Nat) (kind : Access_kind (instArch_armFull).arch_ak)
      (value : Option (BitVec (8 * size))) (tag : Option Bool)

omit hMF in
/-- Project an event. -/
def Event.obs : Event → ObsEvent
  | .barrier b => .barrier b
  | .barrierExt d => .barrierExt d
  | .cacheOp c => .cacheOp (cacheObs c)
  | .tlbi i => .tlbi (tlbiObs i)
  | .translationStart _ => .translationStart
  | .translationEnd _ => .translationEnd
  | .takeException f => .takeException (f.map faultObs)
  | .returnException pa => .returnException pa
  | .memRead pa size va kind tag => .memRead pa size va kind tag
  | .memWrite pa size va kind v tag => .memWrite pa size va kind v tag

omit hMF in
/-- The observable event log. -/
def obsLog (es : Array (Event)) : Array ObsEvent := es.map Event.obs

end IsaWitness.Std.Obs
