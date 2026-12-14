/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StoreProof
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
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreProof
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreStmt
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
public import IsaWitness.ModelIface.Core.Interface.Vocab.Kit.LoadStore.Ordered.Defs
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
public import IsaWitness.ModelIface.Core.Interface.Vocab.Kit.Memory.Defs.AccDescAtomicEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Atomic
public import IsaWitness.ModelIface.Core.Interface.Vocab.Kit.Memory.Defs.Atomic
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AtomicReads
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Exclusive
public import IsaWitness.ModelIface.Core.Interface.Vocab.Kit.Memory.Defs.Exclusive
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
public import IsaWitness.ModelIface.Core.Interface.Vocab.Kit.ReadyBtiStep.Defs
public import IsaWitness.ModelIface.Core.Tools.NoReturn
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrameLeaves
public import IsaWitness.Arch.Interface.UserView
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.Vocab.Model.BtiStep.Defs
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
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Walk.Pair
public import IsaWitness.ModelIface.Step.Shims

/-! Paired physical memory reads and writes. -/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
set_option autoImplicit false
set_option maxHeartbeats 200000

abbrev ReadState := SequentialState Regs oracleChoiceSource

theorem readByte_result (address : Nat) (s : ReadState) :
    (PreSail.readByte address : SailM _) s =
      match s.mem.get? address with
      | some b => .ok b s
      | none => .error (.OutOfMemoryRange address) s := by
  simp only [PreSail.readByte, Bind.bind, EStateM.bind, get, getThe, MonadStateOf.get,
    EStateM.get]
  cases s.mem.get? address <;> rfl

theorem readBytes_ok_present (n address : Nat) (s t : ReadState)
    (out : BitVec (8 * n) × Option Bool)
    (actual : (PreSail.readBytes n address : SailM _) s = .ok out t) :
    t = s ∧ ∀ i < n, ∃ b, s.mem.get? (address + i) = some b := by
  induction n generalizing address t with
  | zero =>
      cases actual
      exact ⟨rfl, fun i hi => (Nat.not_lt_zero i hi).elim⟩
  | succ n ih =>
      cases n with
      | zero =>
          rw [PreSail.readBytes.eq_2] at actual
          cases hb : s.mem.get? address with
          | none =>
              simp only [Bind.bind, EStateM.bind, readByte_result, hb] at actual
              cases actual
          | some b =>
            simp only [Bind.bind, EStateM.bind, readByte_result, hb] at actual
            cases actual
            exact ⟨rfl, fun i hi => ⟨b, by rwa [show i = 0 by omega, Nat.add_zero]⟩⟩
      | succ n =>
          rw [PreSail.readBytes.eq_3 address (n + 1) (by omega)] at actual
          cases hb : s.mem.get? address with
          | none =>
              simp only [Bind.bind, EStateM.bind, readByte_result, hb] at actual
              cases actual
          | some b =>
            simp only [Bind.bind, EStateM.bind, readByte_result, hb] at actual
            cases tailRun : (PreSail.readBytes (n + 1) (address + 1) : SailM _) s with
            | error e t' => rw [tailRun] at actual; cases actual
            | ok read t' =>
                have ⟨state, bytes⟩ := ih (address + 1) t' read tailRun
                rw [tailRun] at actual
                cases read
                cases actual
                refine ⟨state, ?_⟩
                intro i hi
                cases i with
                | zero => exact ⟨b, by simpa only [Nat.add_zero] using hb⟩
                | succ i =>
                    obtain ⟨v, hv⟩ := bytes i (by omega)
                    exact ⟨v,
                           by simpa only [show address + (i + 1) = address + 1 + i by omega]
                               using hv⟩


/-- A successful read can be replayed with the same value when its reached byte lookups agree. -/
theorem readBytes_replay (n address : Nat) (s t : ReadState)
    (out : BitVec (8 * n) × Option Bool)
    (actual : (PreSail.readBytes n address : SailM _) s = .ok out s)
    (same : ∀ i < n, s.mem.get? (address + i) = t.mem.get? (address + i)) :
    (PreSail.readBytes n address : SailM _) t = .ok out t := by
  induction n generalizing address with
  | zero =>
      cases actual
      rfl
  | succ n ih =>
      have head := same 0 (Nat.zero_lt_succ _)
      simp only [Nat.add_zero] at head
      cases hb : s.mem.get? address with
      | none =>
          obtain ⟨_, bytes⟩ := readBytes_ok_present _ _ _ _ out actual
          obtain ⟨b, found⟩ := bytes 0 (Nat.zero_lt_succ _)
          rw [Nat.add_zero, hb] at found
          cases found
      | some b =>
          have other : t.mem.get? address = some b := head.symm.trans hb
          cases n with
          | zero =>
              rw [PreSail.readBytes.eq_2] at actual ⊢
              simp only [Bind.bind, EStateM.bind, readByte_result, hb, other] at actual ⊢
              cases actual
              rfl
          | succ n =>
              rw [PreSail.readBytes.eq_3 address (n + 1) (by omega)] at actual ⊢
              simp only [Bind.bind, EStateM.bind, readByte_result, hb, other] at actual ⊢
              cases tailRun : (PreSail.readBytes (n + 1) (address + 1) : SailM _) s with
              | error e u => rw [tailRun] at actual; cases actual
              | ok read u =>
                  have eq := (readBytes_ok_present _ _ _ _ read tailRun).1
                  subst u
                  have matched := ih (address + 1) read tailRun (fun i hi => by
                    simpa only [show address + 1 + i = address + (i + 1) by omega]
                      using same (i + 1) (by omega))
                  rw [tailRun] at actual
                  rw [matched]
                  cases read
                  cases actual
                  rfl

/-- Equal default-zero bytes suffice when the two actual reads both succeed. -/
theorem readBytes_same_value (n address : Nat) (s₁ s₂ t₁ t₂ : ReadState)
    (v₁ v₂ : BitVec (8 * n) × Option Bool)
    (r₁ : (PreSail.readBytes n address : SailM _) s₁ = .ok v₁ t₁)
    (r₂ : (PreSail.readBytes n address : SailM _) s₂ = .ok v₂ t₂)
    (same : ∀ i < n, s₁.mem.getD (address + i) 0 = s₂.mem.getD (address + i) 0) :
    v₁ = v₂ ∧ s₁ = t₁ ∧ s₂ = t₂ := by
  obtain ⟨end₁, present₁⟩ := readBytes_ok_present _ _ _ _ _ r₁
  obtain ⟨end₂, present₂⟩ := readBytes_ok_present _ _ _ _ _ r₂
  subst t₁
  subst t₂
  have found : ∀ i < n, s₁.mem.get? (address + i) = s₂.mem.get? (address + i) := by
    intro i hi
    obtain ⟨a, ha⟩ := present₁ i hi
    obtain ⟨b, hb⟩ := present₂ i hi
    have equal := same i hi
    rw [Std.ExtHashMap.getD_eq_getD_getElem?, Std.ExtHashMap.getD_eq_getD_getElem?] at equal
    change (s₁.mem.get? (address + i)).getD 0 = (s₂.mem.get? (address + i)).getD 0 at equal
    rw [ha, hb] at equal ⊢
    exact congrArg some equal
  have replay := readBytes_replay _ _ _ _ _ r₁ found
  rw [r₂] at replay
  cases replay
  exact ⟨rfl, rfl, rfl⟩
end

section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open IsaWitness.Std
set_option autoImplicit false
set_option maxHeartbeats 200000

abbrev Request (n : Nat) :=
  Mem_read_request n 64 (BitVec 56) (Option TranslationInfo) arm_acc_type

def afterRead {n : Nat} (req : Request n) (s : IsaWitness.Std.State) : IsaWitness.Std.State :=
  let ev := .memRead req.pa.toNat n (req.va.map (·.toNat)) req.access_kind req.tag
  { s with events := s.events.push ev }

theorem read_request_ok {n : Nat} (req : Request n) (s t : IsaWitness.Std.State)
    (out : Sail.Result (BitVec (8 * n) × Option Bool) Fault)
    (ran : (PreSail.sail_mem_read req : SailM _) s = .ok out t) :
    ∃ value, out = .Ok value ∧ t = afterRead req s ∧
      (PreSail.readBytes n req.pa.toNat : SailM _) (afterRead req s) = .ok value (afterRead req s)
          :=
        by
  rw [PreSail.sail_mem_read_eq] at ran
  simp only [Bind.bind, EStateM.bind, Pure.pure, EStateM.pure, PreSail.logEvent_apply] at ran
  cases bytes : (PreSail.readBytes n req.pa.toNat : SailM _) (afterRead req s) with
  | error e u =>
      have bytesRaw := bytes
      unfold afterRead at bytesRaw
      rw [bytesRaw] at ran
      cases ran
  | ok v u =>
      have final := (readBytes_ok_present _ _ _ _ _ bytes).1
      subst u
      have bytesRaw := bytes
      unfold afterRead at bytesRaw
      rw [bytesRaw] at ran
      cases ran
      exact ⟨v, rfl, rfl, rfl⟩

theorem paired_read_request {n : Nat} (req : Request n) (s₁ s₂ t₁ t₂ : IsaWitness.Std.State)
    (v₁ v₂ : Sail.Result (BitVec (8 * n) × Option Bool) Fault)
    (r₁ : (PreSail.sail_mem_read req : SailM _) s₁ = .ok v₁ t₁)
    (r₂ : (PreSail.sail_mem_read req : SailM _) s₂ = .ok v₂ t₂)
    (same : ∀ i < n, s₁.mem.getD (req.pa.toNat + i) 0 = s₂.mem.getD (req.pa.toNat + i) 0) :
    v₁ = v₂ ∧ t₁ = afterRead req s₁ ∧ t₂ = afterRead req s₂ := by
  obtain ⟨b₁, rfl, end₁, bytes₁⟩ := read_request_ok req s₁ t₁ _ r₁
  obtain ⟨b₂, rfl, end₂, bytes₂⟩ := read_request_ok req s₂ t₂ _ r₂
  have b := (readBytes_same_value _ _ _ _ _ _ _ _ bytes₁ bytes₂ same).1
  exact ⟨congrArg Sail.Result.Ok b, end₁, end₂⟩
end

section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open IsaWitness.Std
set_option autoImplicit false
set_option maxHeartbeats 200000

theorem writeList_preserves_agreement (updates : List (Nat × BitVec 8)) (s t : State) (pa : Nat)
    (same : s.mem.getD pa 0 = t.mem.getD pa 0) :
    (updates.foldl (fun m w => m.insert w.1 w.2) s.mem).getD pa 0 =
      (updates.foldl (fun m w => m.insert w.1 w.2) t.mem).getD pa 0 := by
  induction updates generalizing s t with
  | nil => exact same
  | cons w updates ih =>
      simp only [List.foldl_cons]
      apply ih (s := { s with mem := s.mem.insert w.1 w.2 })
        (t := { t with mem := t.mem.insert w.1 w.2 })
      dsimp only
      simp only [Std.ExtHashMap.getD_insert]
      split <;> first | rfl | exact same

theorem memWrite_preserves_agreement {n : Nat}
    (req : Mem_write_request n 64 (BitVec 56) (Option ArmFull.TranslationInfo) ArmFull.arm_acc_type)
    (v : BitVec (8 * n)) (hv : req.value = some v) (s t s' t' : State)
    (run₁ : (PreSail.sail_mem_write req : SailM (Sail.Result (Option Bool) ArmFull.Fault)) s =
      .ok (.Ok (some true)) s')
    (run₂ : (PreSail.sail_mem_write req : SailM (Sail.Result (Option Bool) ArmFull.Fault)) t =
      .ok (.Ok (some true)) t') :
    ∀ pa, s.mem.getD pa 0 = t.mem.getD pa 0 → s'.mem.getD pa 0 = t'.mem.getD pa 0 := by
  rw [Mem.Store.sailMemWrite_run req v hv s] at run₁
  rw [Mem.Store.sailMemWrite_run req v hv t] at run₂
  cases run₁
  cases run₂
  exact fun pa same => writeList_preserves_agreement _ s t pa same
end

section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Leak
set_option autoImplicit false
set_option maxHeartbeats 300000

theorem memRead_successAppends {n : Nat} (req : Request n) :
    SuccessAppends (PreSail.sail_mem_read req : SailM _) := by
  intro s t v success
  obtain ⟨_, _, final, _⟩ := read_request_ok req s t v success
  exact ⟨[.memRead req.pa.toNat n (req.va.map (·.toNat)) req.access_kind req.tag],
    by simp only [AppendsEvents, final, afterRead, Array.toList_push]⟩

theorem memRead_pairedSuccess {n : Nat} (req : Request n) :
    PairedSuccess (PreSail.sail_mem_read req : SailM _) := by
  intro s t u v a b left right views runLeft runRight leftAppend rightAppend read
  let event : Event := .memRead req.pa.toNat n (req.va.map (·.toNat)) req.access_kind req.tag
  obtain ⟨_, _, h₁, _⟩ := read_request_ok req s u a runLeft
  obtain ⟨_, _, h₂, _⟩ := read_request_ok req t v b runRight
  have l : AppendsEvents s u [event] :=
    by simp only [AppendsEvents, h₁, afterRead, Array.toList_push, event]
  have r : AppendsEvents t v [event] :=
    by simp only [AppendsEvents, h₂, afterRead, Array.toList_push, event]
  have l' := (eventDelta_of_appends leftAppend).symm.trans (eventDelta_of_appends l)
  have r' := (eventDelta_of_appends rightAppend).symm.trans (eventDelta_of_appends r)
  subst left right
  have same : ∀ i < n, s.mem.getD (req.pa.toNat + i) 0 = t.mem.getD (req.pa.toNat + i) 0 := by
    intro i hi
    exact read (req.pa.toNat + i) (by
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, event,
                 IsaWitness.Std.Leak.readBytes]
      apply List.mem_range'.mpr
      exact ⟨i, hi, by simp [Nat.add_comm]⟩)
  have result := (paired_read_request req s t u v a b runLeft runRight same).1
  exact ⟨result, rfl, by
    rw [h₁, h₂]; exact ⟨⟨views.regs, views.oracle, views.occurrences⟩, fun _ eq => eq⟩⟩

abbrev WriteRequest (n : Nat) :=
  Mem_write_request n 64 (BitVec 56) (Option TranslationInfo) arm_acc_type

theorem memWrite_successAppends {n : Nat} (req : WriteRequest n) (value : BitVec (8 * n))
    (hv : req.value = some value) : SuccessAppends (PreSail.sail_mem_write req : SailM _) := by
  intro s t v success
  rw [Mem.Store.sailMemWrite_run req value hv s] at success
  cases success
  exact ⟨[.memWrite req.pa.toNat n (req.va.map (·.toNat)) req.access_kind req.value req.tag],
    by simp only [AppendsEvents, Array.toList_push]⟩

theorem memWrite_pairedSuccess {n : Nat} (req : WriteRequest n) (value : BitVec (8 * n))
    (hv : req.value = some value) : PairedSuccess (PreSail.sail_mem_write req : SailM _) := by
  intro s t u v a b left right views runLeft runRight leftAppend rightAppend _
  let event : Event :=
    .memWrite req.pa.toNat n (req.va.map (·.toNat)) req.access_kind req.value req.tag
  have eventLeft := Mem.Store.sailMemWrite_run req value hv s
  have eventRight := Mem.Store.sailMemWrite_run req value hv t
  rw [eventLeft] at runLeft
  rw [eventRight] at runRight
  cases runLeft
  cases runRight
  have l' : left = [event] := (eventDelta_of_appends leftAppend).symm.trans
    (eventDelta_of_appends (by simp only [AppendsEvents, Array.toList_push, event]))
  have r' : right = [event] := (eventDelta_of_appends rightAppend).symm.trans
    (eventDelta_of_appends (by simp only [AppendsEvents, Array.toList_push, event]))
  subst left right
  exact ⟨rfl, rfl, ⟨views.regs, views.oracle, views.occurrences⟩,
    memWrite_preserves_agreement req value hv s t _ _ eventLeft eventRight⟩
end

section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false
set_option maxHeartbeats 350000

theorem checkedPhysMemRead (ad : AddressDescriptor) (n : Nat) (acc : AccessDescriptor)
    (ti : Option TranslationInfo)
    (gic : Checked (__ReadGIC (Sail.BitVec.extractLsb ad.paddress.address 15 0))) :
    Checked (PhysMemRead ad n acc ti) := by
  unfold PhysMemRead
  dsimp only
  split
  · exact checkedBind gic (fun value => pairedPure _)
  · split
    · exact pairedPure _
    · refine checkedBind (first := show SailM _ from
        PreSail.sail_mem_read (read_request acc ti n ad.vaddress ad.paddress.address))
        ⟨memRead_successAppends _, memRead_pairedSuccess _⟩ ?_
      intro result
      exact pairedPure _

theorem checkedPhysMemWrite (ad : AddressDescriptor) (n : Nat) (acc : AccessDescriptor)
    (ti : Option TranslationInfo) (value : BitVec (8 * n))
    (gic : Checked (__WriteGIC (Sail.BitVec.extractLsb ad.paddress.address 15 0)
      (Sail.BitVec.castWidth value))) :
    Checked (PhysMemWrite ad n acc ti value) := by
  unfold PhysMemWrite
  dsimp only
  split
  · exact checkedBind gic (fun _ => pairedPure _)
  · split
    · exact pairedPure _
    · refine checkedBind (first := show SailM _ from
        PreSail.sail_mem_write (write_request acc ti n ad.vaddress ad.paddress.address
          (Sail.BitVec.castWidth value)))
        ⟨memWrite_successAppends _ _ rfl, memWrite_pairedSuccess _ _ rfl⟩ ?_
      intro result
      exact pairedPure _


theorem pure_success {α : Type} {a b : α} {s t : IsaWitness.Std.State}
    (h : (pure a : SailM α) s = .ok b t) : a = b := (EStateM.Result.ok.inj h).1

theorem physMemRead_success_status {ad : AddressDescriptor} {n : Nat} {acc : AccessDescriptor}
    {ti : Option TranslationInfo} {s t : IsaWitness.Std.State}
        {out : PhysMemRetStatus × BitVec (8 * n)}
    (h : PhysMemRead ad n acc ti s = .ok out t) : out.1 = CreatePhysMemRetStatus .Fault_None := by
  unfold PhysMemRead at h
  dsimp only at h
  split at h
  · obtain ⟨_, _, _, ret⟩ := bind_success _ _ h
    simpa only using (congrArg Prod.fst (pure_success ret)).symm
  · split at h
    · simpa only using (congrArg Prod.fst (pure_success h)).symm
    · obtain ⟨result, mid, step, ret⟩ := bind_success _ _ h
      change (PreSail.sail_mem_read
        (read_request acc ti n ad.vaddress ad.paddress.address) : SailM
            _) s = .ok result mid at step
      obtain ⟨⟨value, tag⟩, rfl, _, _⟩ := read_request_ok _ _ _ _ step
      simpa only using (congrArg Prod.fst (pure_success ret)).symm

theorem physMemWrite_success_status {ad : AddressDescriptor} {n : Nat} {acc : AccessDescriptor}
    {ti : Option TranslationInfo} {value : BitVec (8 * n)} {s t : IsaWitness.Std.State}
        {out : PhysMemRetStatus}
    (h : PhysMemWrite ad n acc ti value s = .ok out t) : out = CreatePhysMemRetStatus .Fault_None :=
      by
  unfold PhysMemWrite at h
  dsimp only at h
  split at h
  · obtain ⟨_, _, _, ret⟩ := bind_success _ _ h
    exact (pure_success ret).symm
  · split at h
    · exact (pure_success h).symm
    · obtain ⟨result, mid, step, ret⟩ := bind_success _ _ h
      change (PreSail.sail_mem_write
        (write_request acc ti n ad.vaddress ad.paddress.address (Sail.BitVec.castWidth value)) :
            SailM _)
        s = .ok result mid at step
      rw [Mem.Store.sailMemWrite_run (write_request acc ti n ad.vaddress ad.paddress.address
        (Sail.BitVec.castWidth value)) (Sail.BitVec.castWidth value) rfl s] at step
      cases step
      exact (pure_success ret).symm
end
