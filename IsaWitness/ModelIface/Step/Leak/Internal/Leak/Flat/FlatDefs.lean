/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CallEventsV1Mem
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Flat.FlatLE
public import IsaWitness.ModelIface.Arch.Interface.Defs.Debug.Defs.OffStmt
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.OffStmt
public import IsaWitness.Arch.Interface.Exception.Drive
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Feat
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Drive
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Entry
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchControl
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchLocal
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.FetchLocal
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.FetchStmt
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchTransport
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchWord
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.V22
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.V22
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.LoadStore.Pair
public import IsaWitness.ModelIface.Arch.Interface.Defs.LoadStore.Pair.Defs
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.CallFootprintCore
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.LoadChunk
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.LoadSingleRaw
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.MemPlanStmt
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.MemReadPair
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreCross
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreLocal
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreProof
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreStmt
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.LoadRead2
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.LoadSingle
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Internal.LoadSingle
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.MemReadCross
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.MemReadPair
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.ReadPlanCore
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StoreCross
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StoreLocal
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Internal.StoreLocal
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StoreOrd
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StorePair
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StorePairU
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StoreProof
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StoreUnaligned
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Det
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Draws
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Facts
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.L2.AFDB
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.L2.Igp
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.L2.Loop
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.L2.TopFull
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.PropsUpd
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.PropsWalk
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Run
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Wf
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Det
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Draws
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Endian
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Facts
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.AFDB
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.Igp
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.Loop
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.Pre
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.S1Top
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.Tail
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.TopAddr
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.TopFrame
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.TopFull
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Internal.Props
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.PropsWalk
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Run
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Wf
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Internal.Wf
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.WpDet
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Draw
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.GPR
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.SP
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubImm.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubShift.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.AddSubShift.Core.Lemmas
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.BtiEffects
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.BtiEffects.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.ObservationFrame.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.ObservationFrame
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.ObservationFrame.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.RmwFrame
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.SourceLoopFrames.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SourceLoopFrames
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SourceLoopFrames.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.SuccessFrame.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SuccessFrame
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SuccessFrame.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.EodCases
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.EodCases
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.EodCases.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.FeatureGate.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Align
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Align.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.BigEndian
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.BigEndian.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Effects
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Effects.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Ordered
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Ordered.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.PairFrames
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Reads
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Reads.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.SIMDFPPairFrames
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.WbDecode
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.WbDecode.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Writeback
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Writeback.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDesc
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescAtomicEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Atomic
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AtomicReads
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Exclusive
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.GcsPush
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MemStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MpamEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Security
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescAtomicEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.Atomic
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.Exclusive
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.GcsPush
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.MemStep
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.MpamEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.Security
public import IsaWitness.ModelIface.Core.Tools.Pilot.BitFieldSummary
public import IsaWitness.ModelIface.Core.Tools.Pilot.DemandedProjection
public import IsaWitness.ModelIface.Core.Tools.Pilot.Driver
public import IsaWitness.ModelIface.Core.Tools.Pilot.Driver.Defs
public import IsaWitness.ModelIface.Core.Tools.Pilot.ExceptLoop
public import IsaWitness.ModelIface.Core.Tools.Pilot.FiniteControl
public import IsaWitness.ModelIface.Core.Tools.Pilot.InvariantLoop
public import IsaWitness.ModelIface.Core.Tools.Pilot.Log
public import IsaWitness.ModelIface.Core.Tools.Pilot.LoopFrame
public import IsaWitness.ModelIface.Core.Tools.Pilot.ModelInterfaceGenerator
public import IsaWitness.ModelIface.Core.Tools.Pilot.PureInterface
public import IsaWitness.ModelIface.Core.Tools.Pilot.StepCert
public import IsaWitness.ModelIface.Core.Tools.Pilot.StepRuntime
public import IsaWitness.ModelIface.Core.Tools.Pilot.StructuredFacts
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.RangeFold
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.RangeFold.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.ReadyBtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.ReadyBtiStep.Defs
public import IsaWitness.ModelIface.Core.Tools.NoReturn
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrameLeaves
public import IsaWitness.Arch.Interface.UserView
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorHalves
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorHalves.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorLanes.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.Choice.Defs.DeadDraw
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Choice.Defs.DeadDraw
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Tactic
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Closure.RL
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Closure.WKeep
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.Tools.ReadCongr.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Tools.ReadCongr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.UserView.LocAlg.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Comm
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Copy
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Comm.Field
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ExclusiveMonitorNoME
public import IsaWitness.ModelIface.Step.Shims

/-!
# A27 `MemCallFlatV1`: definitions

* `RealByte s va b`: the user view (`proj`, `el0ReadByte?`) shows byte `b` at `va`.
* `FlatStep c f v f'`: the flat meaning of the memory call `c` on the byte function `f`, returning
    `v`.
* `MemCallReady c s`: the plan side conditions of the call's access
    (the hypotheses of `ReadCallPlan` /
  `WriteCallPlan`), with no address wrap.
* `El0PAInjOn s S` (census A48): no other VA's EL0 data translation reaches the PA of a VA in `S`.
* `DescDisjoint s`: no EL0 data PA overlaps a descriptor byte that any walk reads.
-/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Leak.FlatLE

namespace IsaWitness.Std.Leak
set_option autoImplicit false

@[expose] public section

/-- `b` is the byte at `va` in the user view of `s` (`(proj s).mem`). -/
def RealByte (s : State) (va : Nat) (b : BitVec 8) : Prop :=
  el0ReadByte? s (BitVec.ofNat 64 va) = some b

/-- `f` with the `n` little-endian bytes of `x` stored from `va`. -/
def leStore (f : Nat → BitVec 8) (va n x : Nat) : Nat → BitVec 8 :=
  fun a => if va ≤ a ∧ a < va + n then BitVec.ofNat 8 (x / 256 ^ (a - va)) else f a

/-- The flat meaning of a memory call on a byte function. -/
def FlatStep : {α : Type} → Mem.Call α → (Nat → BitVec 8) → α → (Nat → BitVec 8) → Prop
  | _, .read va size _, f, v, f' => v.toNat = leVal f va.toNat size ∧ f' = f
  | _, .readP va size _ _, f, v, f' => v.toNat = leVal f va.toNat size ∧ f' = f
  | _, .write va size _ x, f, _, f' => f' = leStore f va.toNat size x.toNat
  | _, .writeP va size _ _ x, f, _, f' => f' = leStore f va.toNat size x.toNat
  | _, .writePO va size _ _ _ x, f, _, f' => f' = leStore f va.toNat size x.toNat
  | _, .setExclusive _ _, f, _, f' => f' = f
  | _, .exclusivePass _ _, f, _, f' => f' = f
  | _, _, _, _, _ => False

/-- The bytes a `MemV1` call reads (`w = false`) or writes (`w = true`). -/
def accVAs (w : Bool) {α : Type} (c : Mem.Call α) : List Nat :=
  (memAccs c).flatMap fun (w', va, n) => if w' == w then (List.range n).map (va.toNat + ·) else []

/-- The read plan side conditions (`ReadCallPlan`'s hypotheses). -/
def ReadReady (s : State) (va : BitVec 64) (acc : AccessDescriptor) (n : Nat) (pair : Bool) : Prop
    :=
  ∃ (C : Cfg) (plan : List (Nat × Option LeafUpdate)),
    InScope s va acc C ∧ Mem.Store.DataLoadAcc acc ∧ Mem.Store.MemPremises s ∧
    (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧ (pair = true → n = 8 ∨ n = 16) ∧
    (∀ i < n, InScope s (va + BitVec.ofNat 64 i) acc C) ∧
    Mem.Store.readPlan s va n = some plan ∧ Mem.Store.PlanOk s va acc n plan ∧
    (∀ i < n, ((Mem.Store.planUpd C.ee plan s.mem (i + 1)).get? (plan.getD i (0, none)).1).isSome) ∧
    runVal (BigEndian acc.acctype) s = some false ∧
    ((acc.acqsc || acc.acqpc || acc.relsc) = true → Mem.Store.isAligned va n = true) ∧
    va.toNat + n ≤ 2 ^ 64 ∧ va.getLsbD 55 = false

/-- The write plan side conditions (`WriteCallPlan`'s hypotheses). -/
def WriteReady (s : State) (va : BitVec 64) (acc : AccessDescriptor) (n : Nat) (pair hi : Bool) :
    Prop :=
  ∃ (C : Cfg) (plan : List (Nat × Option LeafUpdate)),
    InScope s va acc C ∧ Mem.Store.DataStoreAcc acc ∧ Mem.Store.MemPremises s ∧
    (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧ (pair = true → (n = 8 ∨ n = 16) ∧ hi = false) ∧
    (∀ i < n, InScope s (va + BitVec.ofNat 64 i) acc C) ∧
    Mem.Store.writePlan s va n = some plan ∧ Mem.Store.PlanOk s va acc n plan ∧
    runVal (BigEndian acc.acctype) s = some false ∧
    ((acc.acqsc || acc.acqpc || acc.relsc) = true → Mem.Store.isAligned va n = true) ∧
    va.toNat + n ≤ 2 ^ 64 ∧ va.getLsbD 55 = false

/-- An exclusive-monitor address check from `s0` (after the monitor flag write for
    `SetExclusiveMonitors`): the
check's access is in translation scope, LSE2 quantity at most 16 bytes, the translation succeeds at
    `s0`, and the
address is a lower-half one. -/
def MonReady (s0 : State) (op : MemOp) (va : BitVec 64) (sz : Int) : Prop :=
  ∃ (C : Cfg) (n pa : Nat) (u : Option LeafUpdate), sz = (n : Int) ∧ n ≤ 16 ∧
    InScope s0 va (Mem.ExclusiveMonitor.monitorAccess op s0) C ∧ Mem.Store.MemPremises s0 ∧
    SecurityEncodingValid s0.regs ∧
    okResult (translate C (memOf s0)
              (accessOf (Mem.ExclusiveMonitor.monitorAccess op s0) (IsAligned__1 va n)) va) =
      some (pa, u) ∧
    va.getLsbD 55 = false

/-- The plan side conditions of a memory call's access. -/
def MemCallReady : {α : Type} → Mem.Call α → State → Prop
  | _, .read va n acc, s => ReadReady s va acc n false
  | _, .readP va n acc pair, s => ReadReady s va acc n pair
  | _, .write va n acc _, s => WriteReady s va acc n false false
  | _, .writeP va n acc pair _, s => WriteReady s va acc n pair false
  | _, .writePO va n acc pair hi _, s => WriteReady s va acc n pair hi
  | _, .setExclusive va sz, s => MonReady (Mem.ExclusiveMonitor.monitorSetState s) .MemOp_LOAD va sz
  | _, .exclusivePass va sz, s => MonReady s .MemOp_STORE va sz
  | _, _, _ => True

/-- **(A48)** At `s`, no EL0 data translation of a VA that differs from one in `S` below the tag
    byte (bits 0..55)
reaches that VA's PA. Tagged aliases (TBI) are the same VA here. -/
def El0PAInjOn (s : State) (S : BitVec 64 → Prop) : Prop :=
  ∀ va, S va → ∀ va' pa, el0ReadPA? s va = some pa → el0ReadPA? s va' = some pa →
    va'.toNat % 2 ^ 56 = va.toNat % 2 ^ 56

/-- No EL0 data PA overlaps a descriptor byte that a data walk reads at `s` (EL0 data pages are not
    page tables). -/
def DescDisjoint (s : State) : Prop :=
  ∀ (x y : BitVec 64) (C : Cfg) (pa : Nat), cfgAt s y = some C → el0ReadPA? s x = some pa →
    ∀ a ∈ (translate C (memOf s) Mem.Store.readAccess y).reads, ∀ i < 8, pa ≠ a + i

/-- **A27 `MemCallFlatV1`.** A covered memory call that returns `v` from `s` to `t`, with its plan
    side conditions,
unaliased written VAs and EL0 data pages disjoint from the tables: its read bytes are visible; for
    any flat memory `f`
agreeing with the user view on the read bytes, some `f'` is the flat step's result, the user view of
    `t` shows `f'`
on the written bytes, and every lower-half (TTBR0, user) byte of the user view that is no written
    byte nor a tagged
alias of one (equal bits 0..55) is unchanged. The call's
access is a lower-half one (`MemCallReady`). -/
def MemCallFlatV1 : Prop :=
  ∀ {α : Type} (c : Mem.Call α), MemV1 c → ∀ (s t : State) (v : α), MemCallReady c s →
    El0PAInjOn s (fun va => va.toNat ∈ accVAs true c) → DescDisjoint s →
    c.run s = .ok v t →
    (∀ va ∈ accVAs false c, ∃ b, RealByte s va b) ∧
    ∀ f : Nat → BitVec 8, (∀ va ∈ accVAs false c, RealByte s va (f va)) →
      ∃ f', FlatStep c f v f' ∧ (∀ va ∈ accVAs true c, RealByte t va (f' va)) ∧
        (∀ va : BitVec 64, va.getLsbD 55 = false → (∀ x ∈ accVAs true c, va.toNat % 2 ^ 56 ≠ x % 2
                                                    ^ 56) →
          el0ReadByte? t va = el0ReadByte? s va)

end

end IsaWitness.Std.Leak
