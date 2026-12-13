/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Kit.UserView
public import IsaWitness.ModelIface.Step.Interface.Ready
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
public import IsaWitness.Std.Kit.Translate.Internal.Equiv  -- `memOf` only; no `TranslateEquiv` use

@[expose] public section

/-!
# `IsaWitness.Std.UserView.Leak.Internal.Leak`: the L1 and L2 sub-obligations of L6 C6 (statements, r5)

L6 component 6 (observation preservation, owned by modsys in CertiFFI) composes facts placed by "who makes it
true". This file states the Sail-level ones:

* the per-cycle real observer `cycleLeak` (input PC plus the cycle's own events, write values erased);
* **L1** (architecture, to be proved in Std): `WalkLeakDetermined`, a translation's events and result are a
  function of the VA, the public controls and the bytes at the descriptor addresses it actually reads; `UserCycleLeakDetermined`, an
  EL0 cycle's observation is a function of public state and its virtual-address trace;
* **L2 data** `CacheGeometry` (measured, no premises) and the hardware premises it parameterizes,
  placed in **L5-B** (hardware contract) per layer-model: `HwLeakOfPhysLinesAt`, `HwUptakeCommitted`,
  `HwFlagUpdatesArch`, and the L5 deployment assumption `PublicInitialMicro` (all four ratified by Doug).
  Residual channels outside the claim: speculative and transient accesses, hardware prefetch, walk-cache and
  TLB-fill timing beyond committed walk reads, contention, operand-dependent timing, DRAM, power and EM.

No IM types appear here. modsys instantiates the secret set `D` from IM ownership (content PAs) and composes.
The L1 statements are unproved; only the small typed-view and uptake bridge lemmas are proved here.
-/

namespace IsaWitness.Std.Leak

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Translate

set_option autoImplicit false

/-! ## The real per-cycle observer -/

/-- Typed view of one observed event, in event order. Memory events are classified by access kind, so walk
descriptor reads and hardware AF/DBM descriptor updates (`AK_ttw`) stay distinct from fetches and ordinary data
accesses; physical address and size are exact. The descriptor LEVEL is not carried by the Sail event: it is the
position of the read in the spec's `Translate.translate ... |>.reads`. Every non-memory event (translation start and
end, exception entry and return, TLBI, cache maintenance, barriers) is kept whole. This is the clock-free MODEL proxy;
physical timing evidence is separate (`HwLeakOfPhysLinesAt`). -/
inductive ObsItem where
  | fetch (pa size : Nat)
  | walkRead (pa size : Nat)
  | flagUpdate (pa size : Nat)
  | dataRead (va : Option Nat) (pa size : Nat)
  | dataWrite (va : Option Nat) (pa size : Nat)
  | archRead (pa size : Nat)
  | archWrite (pa size : Nat)
  | other (e : Event)

/-- Classify an event. Write values are dropped. -/
@[expose] def ObsItem.ofEvent : Event → ObsItem
  | .memRead pa n _ (.AK_ifetch _) _ => .fetch pa n
  | .memRead pa n _ (.AK_ttw _) _ => .walkRead pa n
  | .memRead pa n va (.AK_explicit _) _ => .dataRead va pa n
  | .memRead pa n _ (.AK_arch _) _ => .archRead pa n
  | .memWrite pa n _ (.AK_ttw _) _ _ => .flagUpdate pa n
  | .memWrite pa n va (.AK_explicit _) _ _ => .dataWrite va pa n
  | .memWrite pa n _ _ _ _ => .archWrite pa n
  | e => .other e

/-- Typed per-cycle observation. -/
@[expose] def typedLeak (s t : State) : BitVec 64 × List ObsItem :=
  (s.regs._PC, (eventDelta s t).map ObsItem.ofEvent)

/-- Classification ignores written values. -/
theorem ObsItem.ofEvent_erase (e : Event) : ObsItem.ofEvent (eraseValue e) = ObsItem.ofEvent e := by
  cases e with
  | memWrite pa n va k v tag => cases k <;> rfl
  | _ => rfl

/-- The typed observation is a function of `cycleLeak`, so every C6 equality on `cycleLeak` gives it. -/
theorem typedLeak_of_cycleLeak {s1 t1 s2 t2 : State} (h : cycleLeak s1 t1 = cycleLeak s2 t2) :
    typedLeak s1 t1 = typedLeak s2 t2 := by
  have hpc := congrArg Prod.fst h
  have hes := congrArg (List.map ObsItem.ofEvent ∘ Prod.snd) h
  simp only [cycleLeak, Function.comp, List.map_map] at hpc hes
  have e : (ObsItem.ofEvent ∘ eraseValue) = ObsItem.ofEvent := funext ObsItem.ofEvent_erase
  rw [e] at hes
  simp only [typedLeak, hpc, hes]

/-! ## Low equivalence (Sail level) -/

/-- **L1 `UserCycleLeakDetermined`.** Who makes it true: the architecture (proved in Std from
`WalkLeakDetermined`, the instruction step lemmas and the fetch path). Two EL0 cycles from states that are low
equivalent for secret bytes `D` have the same observation and stay low equivalent, provided:
* the first cycle's fetch and walk reads avoid `D` (code and page tables are public; modsys discharges this from
  ownership: code pages and table pages are outside content);
* both cycles make the same virtual data accesses (the IM `StepObs.accesses`), issue the same maintenance
  operations with the same operands (`maintTrace`; NEEDED INPUT: the IM StepObs has no maintenance operands, so
  modsys supplies it from the program side or scopes EL0 maintenance out), and end at the same PC (the next IM
  step's `pc`).
The content domain grows by writes that can carry task content. Matched AF/DBM updates stay public. Needs TLB
modelling off (the L5 deployment fact), stated as the hypothesis on `s1`. -/
@[expose] def UserCycleLeakDetermined (real : Type) [SailReal real] : Prop :=
  ∀ (D : Nat → Prop) (s1 s2 t1 t2 : State),
    s1.regs.PSTATE.EL = 0#2 → Register.__tlb_enabled.get s1.regs = false →
    LowEq D s1 s2 →
    (__TopLevel (real := real) () : SailM Unit) s1 = .ok () t1 →
    (__TopLevel (real := real) () : SailM Unit) s2 = .ok () t2 →
    (∀ pa ∈ nonDataReadBytes (eventDelta s1 t1), ¬ D pa) →
    dataVATrace (eventDelta s1 t1) = dataVATrace (eventDelta s2 t2) →
    maintTrace (eventDelta s1 t1) = maintTrace (eventDelta s2 t2) →
    t1.regs._PC = t2.regs._PC →
    cycleLeak s1 t1 = cycleLeak s2 t2 ∧
      LowEq (fun pa => D pa ∨ pa ∈ contentWrittenBytes (eventDelta s1 t1)) t1 t2

/-! ## L2 data and L5-B hardware premises -/

/-- **L2 data.** Cache geometry from the machine profile: a cache's set choice depends only on the line address.
Any finer coarsening is conservative (the observer then sees more), so `setOf` may be the line index itself when
the set count is not measured. -/
structure CacheGeometry where
  lineBits : Nat
  setOf : Nat → Nat
  /-- The set of a byte is the set of its line's base address. -/
  line_only : ∀ pa, setOf pa = setOf ((pa >>> lineBits) <<< lineBits)

/-- The line-granular physical access trace of a delta: (set, is-write) per byte range, in order. -/
@[expose] def lineTrace (G : CacheGeometry) (es : List Event) : List (Nat × Bool) :=
  es.flatMap fun e => (readBytes e).map (fun pa => (G.setOf pa, false)) ++
    (writeBytes e).map (fun pa => (G.setOf pa, true))

/-- Event deltas of consecutive cuts of an execution. -/
@[expose] def deltas : List State → List (List Event)
  | s :: t :: rest => eventDelta s t :: deltas (t :: rest)
  | _ => []

/-- The per-cycle line trace of a run, each cycle at its own core's geometry. `cores` lists the core of each cycle
(C6 binds it to `CertiFFI.IM.IMEventAt.core` of the indexed piece containing that cycle; for GB10,
`gb10CoreView.Core = Fin gb10.peCount`). This is the COMMITTED (architectural) trace: the model's events only. -/
@[expose] def lineTraceAt {Core : Type} (G : Core → CacheGeometry) (cores : List Core)
    (run : List State) :
    List (Core × List (Nat × Bool)) :=
  List.zipWith (fun c es => (c, lineTrace (G c) es)) cores (deltas run)

/-- A per-cycle physical line trace of a run on a core schedule: every line the physical PE touched in each cycle,
including speculative, prefetch and walk-cache activity. Opaque hardware data, like `hwLeak`. -/
@[expose] abbrev PhysLines (Core : Type) := List Core → List State → List (Core × List (Nat × Bool))

/-- **L5-B `HwLeakOfPhysLinesAt`** (observer-model premise). STATUS: ratified, Doug 2026-12-06T22:20Z, as
`HwLeakOfLinesAt`, here stated over the PHYSICAL line trace so that uptake is a separate premise
(`HwUptakeCommitted`, ratified 2026-12-07T01:47Z). The hardware's timing-visible leakage of an execution
scheduled on `cores` is a function of the public initial microarchitectural state and the per-cycle physical
(core, line trace). The core schedule is a public input (C6-DRIVE).
SCOPE (Doug's ruling): the observer is cache line occupancy only. It EXCLUDES resource contention (execution
ports, functional units, interconnect), operand-dependent instruction timing (including DIT off), DRAM row and bank
effects, and power or EM channels. -/
@[expose] def HwLeakOfPhysLinesAt {L Micro Core : Type} (micro : State → Micro)
    (phys : PhysLines Core)
    (hwLeak : List Core → List State → L) : Prop :=
  ∃ F : Micro → List (Core × List (Nat × Bool)) → L, ∀ (cores : List Core) (s : State) (rest : List State),
    cores.length = (deltas (s :: rest)).length →
      hwLeak cores (s :: rest) = F (micro s) (phys cores (s :: rest))

/-- **L5 `PublicInitialMicro`** (deployment assumption). STATUS: ratified, Doug 2026-12-06T22:20Z, as an explicit
deployment assumption only (no hardware or architectural grounding claimed). The two compared executions start
from the same microarchitectural state (no secret-dependent co-resident cache or predictor state at window start:
flush or partitioning). A hypothesis where C6 composes. -/
@[expose] def PublicInitialMicro {Micro : Type} (micro : State → Micro)
    (s1 s2 : State) : Prop := micro s1 = micro s2

/-- **L5-B `HwUptakeCommitted`** (uptake, scoped form). STATUS: ratified, Doug 2026-12-07T01:47Z (U1); the r4
same-history form was not ratified, and the modelled alternative (every physical access a function of public data and
the committed trace) was dropped. The physical line trace considered by the claim is exactly the committed
model trace on the scheduled PE. Scope: the C6 claim covers the leakage of COMMITTED accesses only. Speculative
accesses (including Spectre-class transient loads and stores), hardware prefetches, and timing-visible walk
activity beyond the committed walk reads (walk caches, TLB fills) are OUTSIDE the claim and are listed as residual
channels. `phys` is then the committed-access component of the physical trace. -/
@[expose] def HwUptakeCommitted {Core : Type} (G : Core → CacheGeometry)
    (phys : PhysLines Core) : Prop :=
  ∀ (cores : List Core) (run : List State), cores.length = (deltas run).length →
    phys cores run = lineTraceAt G cores run

/-- **`HwLeakOfLinesAt`** (r5: DERIVED, no longer a premise). The leakage is a function of the public initial
microstate and the committed per-cycle line trace. C6 consumes this form. It follows from the observer premise and
committed uptake (`hwLeakOfLinesAt_of_committed`). -/
@[expose] def HwLeakOfLinesAt {L Micro Core : Type} (G : Core → CacheGeometry)
    (micro : State → Micro)
    (hwLeak : List Core → List State → L) : Prop :=
  ∃ F : Micro → List (Core × List (Nat × Bool)) → L, ∀ (cores : List Core) (s : State) (rest : List State),
    cores.length = (deltas (s :: rest)).length →
      hwLeak cores (s :: rest) = F (micro s) (lineTraceAt G cores (s :: rest))

/-- Scoped composition: observer over the committed component plus committed uptake. -/
theorem hwLeakOfLinesAt_of_committed {L Micro Core : Type} {G : Core → CacheGeometry} {micro : State → Micro}
    {phys : PhysLines Core} {hwLeak : List Core → List State → L}
    (observer : HwLeakOfPhysLinesAt micro phys hwLeak) (uptake : HwUptakeCommitted G phys) :
    HwLeakOfLinesAt G micro hwLeak := by
  obtain ⟨F, hF⟩ := observer
  exact ⟨F, fun cores s rest len => (hF cores s rest len).trans (by rw [uptake cores _ len])⟩

/-- Hardware descriptor writes of a delta: the translation-table-walk writes (address and value). -/
@[expose] def ttwWrites (es : List Event) : List (Nat × Option (List Bool)) :=
  es.filterMap fun
    | .memWrite pa n _ (.AK_ttw _) v _ => some (pa, v.map fun b => (List.range (8 * n)).map b.getLsbD)
    | _ => none

/-- **L5-B `HwFlagUpdatesArch`** (hardware contract; L2 supplies FEAT_HAFDBS / HAFT presence). STATUS: ratified,
Doug 2026-12-06T22:20Z, as an architectural premise (FEAT_HAFDBS updates are defined by the Arm ARM; the GB10
release controls set TCR_EL2.HA = HD = 1). The hardware's
own AF/dirty-state descriptor updates of an execution (`hwFlags`, observed on the physical machine) are exactly
the model's translation-table-walk writes, i.e. the leaf update of an allowed result of `Translate.translate`. -/
@[expose] def HwFlagUpdatesArch
    (hwFlags : List State → List (List (Nat × Option (List Bool)))) : Prop :=
  ∀ run : List State, hwFlags run = (deltas run).map ttwWrites

end IsaWitness.Std.Leak
