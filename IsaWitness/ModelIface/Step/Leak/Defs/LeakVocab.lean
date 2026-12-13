/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.DataVATraceV3
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleExplicitV3
public import IsaWitness.ModelIface.Step.Interface.Ready
public import IsaWitness.Cycle.Interface.S3.CensusDefs
public import IsaWitness.ModelIface.Core.Interface.S1
public import IsaWitness.Arch.Interface.Translate.View

@[expose] public noncomputable section
/-! # IsaWitness.ModelIface.Step.Leak.Defs.LeakVocab

NEW (SPRINT-90, D809, cycle-design): v10 definitions the Step LeakFacts statements use that rewrite
lacks,
verbatim (v10 branch boss-restore/evidence), each in its v10 namespace. `DescDisjoint` inlines
`Mem.Store.readAccess` (D821: no copies; its
Arch-side module is not importable from Step). -/
set_option autoImplicit false

-- v10 IsaWitness/Std/UserView/Leak/Internal/Leak/Flat/FlatDefs.lean
namespace IsaWitness.Std.Leak
open IsaWitness.Std IsaWitness.Std.Translate
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
def DescDisjoint (s : State) : Prop :=
  ∀ (x y : BitVec 64) (C : Cfg) (pa : Nat), cfgAt s y = some C → el0ReadPA? s x = some pa →
    ∀ a ∈ (translate C (memOf s)
      { fetch := false, read := true, write := false, aligned := true } y).reads, ∀ i < 8, pa ≠ a +
          i
end IsaWitness.Std.Leak

-- v10 IsaWitness/Std/UserView/Leak/Internal/Leak/Flat/FlatDefs.lean
namespace IsaWitness.Std.Leak
open IsaWitness.Std IsaWitness.Std.Translate
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
def El0PAInjOn (s : State) (S : BitVec 64 → Prop) : Prop :=
  ∀ va, S va → ∀ va' pa, el0ReadPA? s va = some pa → el0ReadPA? s va' = some pa →
    va'.toNat % 2 ^ 56 = va.toNat % 2 ^ 56
end IsaWitness.Std.Leak

-- v10 IsaWitness/Std/Cycle/Proof/TakenMemStepsDefs.lean
namespace IsaWitness.Std.Cycle
open Sail ArmFull IsaWitness.Std
def OkWritePage (s : State) (a : Nat) : Prop :=
  ∃ (va : BitVec 64) (c : Translate.Cfg) (acc : Translate.Access), Translate.cfgAt s va = some c ∧
    acc.write = true ∧ ∃ alt ∈ (Translate.translate c (Translate.memOf s) acc va).alts,
      ∃ pa attrs nG gp, alt.outcome = .ok pa attrs nG gp ∧ a / 4096 = pa / 4096
end IsaWitness.Std.Cycle

-- v10 IsaWitness/Std/Cycle/Proof/TakenMemStepsDefs.lean
namespace IsaWitness.Std.Cycle
open Sail ArmFull IsaWitness.Std
def DescStep (c : Translate.Cfg) (d d' : BitVec 64) : Prop :=
  Translate.FlagsOnly d d' ∧ (d.toNat.testBit 10 = true → d'.toNat.testBit 10 = true) ∧
  (c.ha = false → d'.toNat.testBit 10 = d.toNat.testBit 10) ∧
  (c.dbmWritable d.toNat = true ∨ d'.toNat.testBit 7 = d.toNat.testBit 7)
end IsaWitness.Std.Cycle

-- v10 IsaWitness/Std/Cycle/Proof/TakenMemStepsDefs.lean
namespace IsaWitness.Std.Cycle
open Sail ArmFull IsaWitness.Std
def TakenInv (s e : State) : Prop :=
  e.tags = s.tags ∧
  (∀ a : Nat, e.mem.get? a ≠ s.mem.get? a →
    OkWritePage s a ∨
    ∃ (va : BitVec 64) (c : Translate.Cfg) (acc : Translate.Access), Translate.cfgAt s va = some c ∧
      ∃ d ∈ (Translate.translate c (Translate.memOf s) acc va).reads, d ≤ a ∧ a < d + 8) ∧
  (∀ (va : BitVec 64) (c : Translate.Cfg) (acc : Translate.Access), Translate.cfgAt s va = some c →
    ∀ d ∈ (Translate.translate c (Translate.memOf s) acc va).reads,
      DescStep c (Translate.readDesc (Translate.memOf s) c.ee d) (Translate.readDesc
          (Translate.memOf e) c.ee d)) ∧
  (∀ a : Nat, (s.mem.get? a).isSome → (e.mem.get? a).isSome)
end IsaWitness.Std.Cycle

-- v10 IsaWitness/Std/UserView/Cycle/Internal/ThisInstrA64.lean
namespace IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.Std.Exception.Drive
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
def ThisInstrA64 (r : Regs) : Prop := r.«__ThisInstrEnc» = .__A64
end IsaWitness.Std.UserView

-- v10 IsaWitness/Std/Cycle/Kit/Frame/Defs/ExecFrame.lean
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull IsaWitness.Std IsaWitness.Std.UserView
def ExecFrame (r : ArmFull.Regs) : Prop := CycleSynchronousEntryConfig r ∧ ThisInstrA64 r
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness/Std/Cycle/Kit/Step/Defs/RunOK2.lean
namespace IsaWitness.Std.Cycle.Proof
open IsaWitness.Std IsaWitness.Std.UserView
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
def ExecW (sX u : State) : Prop :=
  CycleExecReady u ∧ ExecFrame u.regs ∧ KernelMaintainedCfg u.regs ∧ Register.ShouldAdvanceIT.get
      u.regs = false ∧
    (∀ va, Translate.cfgAt u va = Translate.cfgAt sX va) ∧ Cycle.TakenInv sX u
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness/Std/Cycle/Kit/Step/Defs/RunOK2.lean
namespace IsaWitness.Std.Cycle.Proof
open IsaWitness.Std IsaWitness.Std.UserView
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
def ExecInv (sX u : State) : Prop :=
  ExecW sX u ∧ Agree Exception.Iesb.entryReadLocs sX.regs u.regs
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness/Std/Cycle/Kit/Step/Defs/RunOK2.lean
namespace IsaWitness.Std.Cycle.Proof
open IsaWitness.Std IsaWitness.Std.UserView
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
def ExecInvW (W : Footprint) (sX u : State) : Prop :=
  ExecInv sX u ∧ W.restore sX.regs u.regs = sX.regs
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness/Std/UserView/Leak/Internal/Leak/CycleSkeleton.lean
namespace IsaWitness.Std.Leak
open IsaWitness.Std IsaWitness.Std.UserView
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
def EventsPrefix (s t : State) : Prop :=
  ∃ δ : List Event, t.events.toList = s.events.toList ++ δ
end IsaWitness.Std.Leak

-- v10 IsaWitness/Std/UserView/Leak/Internal/Leak/CallEventsV1Lift.lean
namespace IsaWitness.Std.Leak
open IsaWitness.Std IsaWitness.Std.UserView
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
abbrev VByte := Bool × Option Nat
end IsaWitness.Std.Leak

-- v10 IsaWitness/Std/UserView/Leak/Internal/Leak/CallEventsV1Lift.lean
namespace IsaWitness.Std.Leak
open IsaWitness.Std IsaWitness.Std.UserView
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
def accBytes (accs : List (Bool × BitVec 64 × Nat)) : List VByte :=
  accs.flatMap fun a =>
      (List.range a.2.2).map fun i => (a.1, some (a.2.1 + BitVec.ofNat 64 i).toNat)
end IsaWitness.Std.Leak

-- v10 IsaWitness/Std/UserView/Leak/Internal/Leak/CycleExplicitV2.lean
namespace IsaWitness.Std.Leak
open IsaWitness.Std IsaWitness.Std.UserView
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
def isExplicitV2 : Access_kind arm_acc_type → Bool
  | .AK_explicit _ => true
  | .AK_arch (.SAcc_ASIMD _) => true
  | _ => false
end IsaWitness.Std.Leak

-- v10 IsaWitness/Std/UserView/Leak/Internal/Leak/CycleExplicitV2.lean
namespace IsaWitness.Std.Leak
open IsaWitness.Std IsaWitness.Std.UserView
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
def dataVATraceV2 (es : List Event) : List (Option Nat × Nat × Bool) :=
  es.filterMap fun
    | .memRead _ n va k _ => if isExplicitV2 k then some (va, n, false) else none
    | .memWrite _ n va k _ _ => if isExplicitV2 k then some (va, n, true) else none
    | _ => none
end IsaWitness.Std.Leak

-- v10 IsaWitness/Std/UserView/Leak/Internal/Leak/CallEventsV1Lift.lean
namespace IsaWitness.Std.Leak
open IsaWitness.Std IsaWitness.Std.UserView
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
def traceBytes (tr : List (Option Nat × Nat × Bool)) : List VByte :=
  tr.flatMap fun a => match a.1 with
    | some v => (List.range a.2.1).map fun i => (a.2.2, some ((v + i) % 2 ^ 64))
    | none => [(a.2.2, none)]
end IsaWitness.Std.Leak

-- v10 IsaWitness/Std/UserView/Leak/Internal/Leak/CallEventsV1Lift.lean
namespace IsaWitness.Std.Leak
open IsaWitness.Std IsaWitness.Std.UserView
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
def runBytes (s t : State) : List VByte := traceBytes (dataVATraceV2 (eventDelta s t))
end IsaWitness.Std.Leak

-- v10 IsaWitness/Std/Cycle/Kit/Receipt/Defs/ReadAbort.lean
namespace IsaWitness.Std.Cycle.Proof
open IsaWitness.Std IsaWitness.Std.Mem.Store IsaWitness.Std.Regime IsaWitness.Std.Translate
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Exception IsaWitness.Std.Exception.Drive
open IsaWitness.Std.Mem IsaWitness.Std.Regime
open IsaWitness.Std.UserView.Decode
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
def WriteFpOK (W : Footprint) : Prop :=
  IsaWitness.Std.Cycle.Proof.S3CensusFpCore.WriteFpOKDedup W ∧ W.Pairwise Disj ∧ W.Nodup
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness/Std/UserView/Decode/Memory/Internal/MemoryCrossTerminal.lean
namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std IsaWitness.Std.Mem.Store IsaWitness.Std.Regime IsaWitness.Std.Translate
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
def NormalOrTakenWith {α : Type} (terminal : State → Prop) (act : SailM α) (s : State)
    (P : α → State → Prop) : Prop :=
  (∃ a t, act s = .ok a t ∧ P a t) ∨ ∃ t, act s = .error (.User (.Error_ExceptionTaken ())) t ∧
      terminal t
end IsaWitness.Std.Translate.Proof

-- v10 IsaWitness/Std/UserView/Decode/Handoff/Internal/TakeException.lean
namespace IsaWitness.Std.UserView.Decode
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Std.Kit.Core.ObservationFrame IsaWitness.Std.Kit.Closure
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
def NoOk {α : Type} (m : SailM α) : Prop :=
  ∀ s v t, m s ≠ .ok v t
end IsaWitness.Std.UserView.Decode

-- v10 IsaWitness/Std/UserView/Leak/Internal/Leak/FetchND/Defs.lean
namespace IsaWitness.Std.Leak.FetchND
open IsaWitness.Std.Kit.Closure (St M)
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
/-- The final state of a run, ok or error. -/
@[expose] def fin {ε α : Type} : EStateM.Result ε St α → St
  | .ok _ s => s
  | .error _ s => s
@[irreducible] def NoData {α : Type} (p : M α) : Prop :=
  ∀ s : St, ∃ δ : List Event, (fin (p s)).events.toList = s.events.toList ++ δ ∧ dataVATraceV2 δ =
      []
end IsaWitness.Std.Leak.FetchND

-- v10 IsaWitness/Std/UserView/Leak/Internal/Leak/FetchND/Fetch.lean
namespace IsaWitness.Std.Leak.FetchND
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Kit.Closure.WKeep
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
def EvOK (s t : State) : Prop := ∃ δ, t.events.toList = s.events.toList ++ δ ∧ dataVATraceV2 δ = []
end IsaWitness.Std.Leak.FetchND

-- v10 IsaWitness/Std/UserView/Leak/Internal/Leak/FetchND/MappedV3.lean (private there): the V3
-- data-trace analogues of `FetchND.NoData` and `FetchND.EvOK`, over `dataVATraceV3`.
namespace IsaWitness.Std.Leak.FetchND.V3
open IsaWitness.Std.Kit.Closure (St M)
open IsaWitness.Std
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
def NoData {α : Type} (p : M α) : Prop :=
  ∀ s : St, ∃ δ : List Event, (fin (p s)).events.toList = s.events.toList ++ δ ∧ dataVATraceV3 δ =
      []
def EvOK (s t : State) : Prop := ∃ δ, t.events.toList = s.events.toList ++ δ ∧ dataVATraceV3 δ = []
end IsaWitness.Std.Leak.FetchND.V3
