/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LoadData
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.MemReadCross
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
public import IsaWitness.ModelIface.Arch.Interface.Defs.StepExports
public import IsaWitness.ModelIface.Step.Kit.ArchAliases
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.CallFootprintCore
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.LoadChunk
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.LoadSingleRaw
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.MemPlanStmt
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreCross
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreLocal
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreProof
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreStmt
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.LoadSingle
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Internal.LoadSingle
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StoreCross
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StoreLocal
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Internal.StoreLocal
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StorePair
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
public import IsaWitness.ModelIface.Core.Tools.Quiet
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
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem.Store IsaWitness.Std.Regime IsaWitness.Std.Translate
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)

namespace IsaWitness.Std.Translate.Proof
set_option autoImplicit false

def NormalOrTaken {α : Type} (act : SailM α) (s : State)
    (P : α → State → Prop) : Prop :=
  (∃ a t, act s = .ok a t ∧ P a t) ∨ ∃ t, act s = .error (.User (.Error_ExceptionTaken ())) t

theorem normalOrTaken_bind {α β : Type} {act : SailM α} {s : State}
    {next : α → SailM β} {P : α → State → Prop} {Q : β → State → Prop}
    (first : NormalOrTaken act s P)
    (rest : ∀ a t, P a t → NormalOrTaken (next a) t Q) :
    NormalOrTaken (act >>= next) s Q := by
  rcases first with ⟨a, t, completed, p⟩ | ⟨t, taken⟩
  · rcases rest a t p with ⟨b, u, after, q⟩ | ⟨u, after⟩
    · exact Or.inl ⟨b, u, (bind_okS completed).trans after, q⟩
    · exact Or.inr ⟨u, (bind_okS completed).trans after⟩
  · exact Or.inr ⟨t, by simp only [bind, EStateM.bind, taken]⟩

theorem normalOrTaken_of_run {α : Type} {act : SailM α} {s : State} {P : α → State → Prop}
    (checked : Runs act s P) : NormalOrTaken act s P :=
  Or.inl checked

theorem normalOrTaken_forIn {β : Type} (first size : Nat) (body : Int → β → SailM (ForInStep β))
    (Inv : Nat → β → State → Prop)
    (hstep : ∀ (i : Nat), first ≤ i → i < first + size → ∀ b t, Inv i b t →
      NormalOrTaken (body i b) t (fun r t' => ∃ b', r = .yield b' ∧ Inv (i + 1) b' t'))
    (init : β) (s : State) (h0 : Inv first init s) {r : IntRange}
        (hr : r = RangeFold.boundsFrom first size) :
    NormalOrTaken (forIn (m := SailM) r init body) s (fun b t => Inv (first + size) b t) := by
  subst hr
  have aux (remaining start : Nat) (hs : first ≤ start) (h : start + remaining = first + size)
      (b : β) (t : State)
      (modular : (↑start - (RangeFold.boundsFrom first size).start) %
       (RangeFold.boundsFrom first size).step = 0)
      (hI : Inv start b t) :
      NormalOrTaken (IntRange.forIn'.loop (RangeFold.boundsFrom first size) (fun i _ b => body i b)
                     b start modular) t
        (fun b t => Inv (first + size) b t) := by
    induction remaining generalizing start b t with
    | zero =>
      have outside : ¬ (start : Int) ∈ RangeFold.boundsFrom first size := by
        rw [RangeFold.mem_boundsFrom]; omega
      rw [IntRange.forIn'.loop.eq_1, dite_eq_right outside]
      have atEnd : start = first + size := by omega
      subst atEnd
      exact Or.inl ⟨_, _, rfl, hI⟩
    | succ k ih =>
      have mem : (start : Int) ∈ RangeFold.boundsFrom first size :=
        RangeFold.mem_boundsFrom.mpr ⟨by omega, by omega⟩
      rw [IntRange.forIn'.loop.eq_1, dite_eq_left mem]
      refine normalOrTaken_bind (hstep start hs (by omega) b t hI) fun r t' h => ?_
      obtain ⟨b', rfl, hI'⟩ := h
      exact ih (start + 1) (by omega) (by omega) b' t' (by simp [RangeFold.boundsFrom]) hI'
  exact aux size first (Nat.le_refl _) rfl init s (by simp [RangeFold.boundsFrom]) h0

/-- Once a plain GPR read crosses a 16-byte quantity, the actual Sail read
checks each byte in order and propagates an architectural fault at any byte. -/
theorem memRead2_byteCross_of_guard {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    {n : Nat}
    (scope : IsaWitness.Std.Translate.InScope s va acc c) (data : DataLoadAcc acc)
    (memory : MemPremises s)
    (guard : ∀ t, Frame s t → Runs (AArch64_UnalignedAccessFaults acc va n) t
      (fun b u => b = false ∧ Frame t u))
    (width : n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (pair : Bool)
    (misaligned : IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int))
     = false) (crosses : ¬ inQuantity16 va n)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (Valid : Nat → Regs → Std.ExtHashMap Nat (BitVec 8) → Prop)
    (initial : Valid 0 s.regs s.mem)
    (lane : ∀ i < n, ∀ (aligned : Bool) (t : State), t.regs = s.regs →
      Valid i t.regs t.mem →
      NormalOrTaken (AArch64_MemSingle_read (va + BitVec.ofNat 64 i) 1 acc aligned) t
        (fun _ u => u.regs = s.regs ∧ Valid (i + 1) u.regs u.mem)) :
    NormalOrTaken (Mem_read__2 va n acc pair false) s
      (fun _ t => t.regs = s.regs ∧ Valid n t.regs t.mem) := by
  unfold Mem_read__2
  dsimp only
  simp only [Bool.false_eq_true, ite_false, misaligned, Bool.not_false, noHalves]
  refine normalOrTaken_bind (normalOrTaken_of_run
    (Runs.frameOk (FrameOk.bind (FrameOk.occ 1640) (fun label => FrameOk.undefConstraint label))
      (fun _ _ frame => frame))) fun _ t frame => ?_
  refine normalOrTaken_bind (normalOrTaken_of_run
    (Runs.frameOk (FrameOk.bind (FrameOk.occ 1641)
      (fun label => FrameOk.map (Sail.BitVec.castWidth (m := n * 8))
        (FrameOk.undefBvAt label (Sail.Int.toNatChecked ((n : Int) * 8)))))
      (fun _ _ frame => frame))) fun seed u next => ?_
  have prefixFrame := frame.trans next
  simp only [ite_true]
  refine normalOrTaken_bind (normalOrTaken_of_run
    (guard u prefixFrame)) fun guard cut hguard => ?_
  obtain ⟨rfl, afterGuard⟩ := hguard
  simp only [Bool.false_eq_true, ite_false, pure_bind]
  have beforeQuantity := prefixFrame.trans afterGuard
  have lseOn : HaveLSE2Ext () cut = .ok true cut := by
    rw [HaveLSE2Ext, feature_run, beforeQuantity.1, memory.lse2]
  have n16 : ((n : Int) ≤b 16) = true := by rcases width with rfl | rfl | rfl | rfl <;> rfl
  have quantityFalse :
      (Align_bits (BitVec.subInt (BitVec.addInt va (n : Int)) 1) 16 == Align_bits va 16) = false :=
    by
    unfold inQuantity16 at crosses
    simpa using crosses
  have query :
      (do if ← HaveLSE2Ext () then AllInAlignedQuantity va n 16 else pure false : SailM Bool) cut =
      .ok false cut := by
    rw [bind_okS lseOn]
    simp only [ite_true]
    unfold AllInAlignedQuantity
    rw [bind_okS (show ArmFull.assert ((n : Int) ≤b 16) _ cut = .ok () cut by rw [n16]; rfl)]
    rw [quantityFalse]
    rfl
  rw [bind_assoc]
  refine normalOrTaken_bind (normalOrTaken_of_run
    (⟨false, cut, query, rfl,
      rfl⟩ : Runs (do if ← HaveLSE2Ext () then AllInAlignedQuantity va n 16 else pure false)
      cut (fun b u => b = false ∧ u = cut))) fun b after h => ?_
  obtain ⟨rfl, stateEq⟩ := h
  subst after
  simp only [Bool.false_eq_true, ite_false, Bool.and_false]
  rw [bind_assoc]
  refine normalOrTaken_bind
      (normalOrTaken_of_run (Runs.assert (s := cut) (P := fun _ t => t = cut) (by
    rcases width with rfl | rfl | rfl | rfl <;> rfl) rfl)) fun _ u same => ?_
  subst u
  rw [bind_assoc]
  refine normalOrTaken_bind
      (normalOrTaken_of_run (Runs.assert (s := cut) (P := fun _ t => t = cut) (by
    rcases width with rfl | rfl | rfl | rfl <;> rfl) rfl)) fun _ u same => ?_
  subst u
  try rw [bind_assoc]
  refine normalOrTaken_bind (normalOrTaken_of_run
    (Runs.frameOk (FrameOk.bind (FrameOk.occ 1642)
      (fun label => FrameOk.map _ (FrameOk.undefBV label _))) (fun _ _ f => f))) fun _ u f1 => ?_
  try rw [bind_assoc]
  refine normalOrTaken_bind (normalOrTaken_of_run
    (Runs.frameOk (FrameOk.bind (FrameOk.occ 1643)
      (fun label => FrameOk.map _ (FrameOk.undefBV label _))) (fun _ _ f => f))) fun _ w f2 => ?_
  have ready := beforeQuantity.trans (f1.trans f2)
  have lrcpc : HaveLRCPC3Ext () w = .ok (featureAt w.regs .FEAT_LRCPC3) w := by
    rw [HaveLRCPC3Ext, feature_run]
  have highFirst : (do
      let _ ← HaveLRCPC3Ext ()
      pure false : SailM Bool) w = .ok false w := by
    rw [bind_okS lrcpc]
    rfl
  try rw [bind_assoc]
  refine normalOrTaken_bind (normalOrTaken_of_run
    (⟨false, w, highFirst, rfl, rfl⟩ : Runs (do
      let _ ← HaveLRCPC3Ext (); pure false) w
      (fun b u => b = false ∧ u = w))) fun b out hb => ?_
  obtain ⟨rfl, outEq⟩ := hb
  subst out
  simp only [Bool.false_eq_true, ite_false]
  have first := lane 0 (by omega) false w ready.1
    (by rw [ready.1, ready.2.1]; exact initial)
  simp only [BitVec.add_zero] at first
  try rw [bind_assoc]
  refine normalOrTaken_bind first fun byte u hu => ?_
  obtain ⟨regs, valid⟩ := hu
  obtain ⟨draw, devPage⟩ := devpage2_run u
  try rw [bind_assoc]
  refine normalOrTaken_bind (normalOrTaken_of_run (⟨_, bumpState 1195 u, devPage, rfl, rfl⟩ :
      Runs (ConstrainUnpredictable .Unpredictable_DEVPAGE2) u
        (fun choice t => choice = (if Sail.Int.toNatChecked draw == 0 then .Constraint_FAULT else
                                   .Constraint_NONE) ∧
          t = bumpState 1195 u))) fun choice after post => ?_
  obtain ⟨rfl, same⟩ := post
  subst after
  try rw [bind_assoc]
  refine normalOrTaken_bind
      (normalOrTaken_of_run (Runs.assert (P := fun _ t => t = bumpState 1195 u) (by split <;> rfl)
          rfl)) fun _ after same => ?_
  subst after
  try rw [bind_assoc]
  refine normalOrTaken_bind
    (normalOrTaken_forIn 1 (n - 1) _ (fun i (_ : BitVec (n * 8)) t => t.regs = s.regs ∧ Valid i
                                      t.regs t.mem)
      ?_ _ (bumpState 1195 u) ⟨regs, valid⟩ ?_) fun value final after => ?_
  · intro i lower upper bytes state post
    simp only [addInt_natCast]
    try rw [bind_assoc]
    refine normalOrTaken_bind (lane i (by omega) _ state post.1 post.2) fun next endState effect =>
        ?_
    exact Or.inl ⟨_, _, rfl, _, rfl, effect⟩
  · rw [Int.toNatChecked_of_nonneg _ (by omega)]
    simp [RangeFold.boundsFrom]
    omega
  · have endpoint : 1 + (n - 1) = n := by omega
    rw [endpoint] at after
    rw [data.be]
    simp only [pure_bind]
    refine normalOrTaken_bind (normalOrTaken_of_run
      (⟨_, _, LdstKit.bigEndian_run final (by rw [after.1]; exact scope.execEL0)
        (by rw [after.1]; exact scope.aarch64) (by rw [after.1]; exact scope.noA32)
        (by rw [after.1]; exact scope.aa64el0), rfl⟩ :
      Runs (BigEndian .AccessType_GPR) final (fun _ t => t = LdstKit.BigEnd.bigEndState final)))
          fun _
      endState same => ?_
    subst endState
    have frame := frame_bigEndState final
    exact Or.inl ⟨_, _, rfl, frame.1.trans after.1, by rw [frame.1, frame.2.1]; exact after.2⟩



theorem readDataPost_scopeFrame {s u : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    {n : Nat} {aligned : Bool}
        (dataKind : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD)
    {value : BitVec (n * 8)}
    (post : ReadPost s (translate c (memOf s) (accessOf acc aligned) va) c.ee n value u) :
    u.regs = s.regs ∧
      (∀ x a, (translate c (memOf u) a x).reads = (translate c (memOf s) a x).reads) ∧
      ∀ address : Nat, (s.mem[address]?).isSome → (u.mem[address]?).isSome := by
  obtain ⟨alt, member, pa, attrs, ng, gp, outcome, regs, mem, _, _⟩ := post
  have data : (accessOf acc aligned).fetch = false := by unfold accessOf; rcases dataKind with
      kind | kind <;> rw [kind] <;> rfl
  have singleton : (translate c (memOf s) (accessOf acc aligned) va).alts = [alt] := by
    rcases dataTranslation_cases c (memOf s) (accessOf acc aligned) va data with
      ⟨only, _, _, _, _, one, _⟩ | faults
    · rw [one, List.mem_singleton] at member
      rwa [member]
    · obtain ⟨kind, level, fault⟩ := faults alt member
      rw [fault] at outcome
      cases outcome
  refine ⟨regs, ?_, fun address present => ?_⟩
  · intro x access
    cases upd : alt.update with
    | none =>
      have memEq : memOf u = memOf s := by unfold memOf; rw [mem, upd, applyUpdate]
      rw [memEq]
    | some change =>
      have choose : okResult (translate c (memOf s) (accessOf acc aligned) va) = some
          (pa, some change) :=
        by
        rw [okResult, singleton]
        cases alt with
        | mk out update =>
          change out = .ok pa attrs ng gp at outcome
          change update = some change at upd
          rw [outcome, upd]
      have valid : ValidUpdates (memOf s) c [change] := by
        constructor
        · intro item inside
          rw [List.mem_singleton] at inside
          subst item
          exact valid_of_okResult c (memOf s) (accessOf acc aligned) va choose
        · intro left inLeft right inRight _
          rw [List.mem_singleton] at inLeft inRight
          rw [inLeft, inRight]
      have relate : memOf u = applyUs c.ee (memOf s) [change] := by
        change (fun a => u.mem.getD a 0#8) = _
        rw [mem, upd]
        exact memOf_applyUpdate c.ee s.mem change
      rw [relate]
      exact (translate_after_updates c (memOf s) [change] valid access x).1
  · rw [mem]
    exact applyUpdate_isSome c.ee s.mem alt.update address present

private theorem readPost_scopeFrame {s u : State} {va : BitVec 64} {acc : AccessDescriptor}
    {c : Cfg}
    {n : Nat} {aligned : Bool} (gpr : acc.acctype = .AccessType_GPR)
    {value : BitVec (n * 8)}
    (post : ReadPost s (translate c (memOf s) (accessOf acc aligned) va) c.ee n value u) :
    u.regs = s.regs ∧
      (∀ x a, (translate c (memOf u) a x).reads = (translate c (memOf s) a x).reads) ∧
      ∀ address : Nat, (s.mem[address]?).isSome → (u.mem[address]?).isSome :=
  readDataPost_scopeFrame (.inl gpr) post

/-- The earlier bytes preserve the current walk's read addresses and every initially present byte.
    -/
def StepInt.CrossingReadMemory (s : State) (c : Cfg) (acc : AccessDescriptor) (va : BitVec 64)
    (n : Nat) (mem : Std.ExtHashMap Nat (BitVec 8)) : Prop :=
  (∀ i < n, (translate c (fun a => mem.getD a 0#8) (accessOf acc true) (va + BitVec.ofNat 64
      i)).reads =
      (translate c (memOf s) (accessOf acc true) (va + BitVec.ofNat 64 i)).reads) ∧
    ∀ address : Nat, (s.mem[address]?).isSome → (mem[address]?).isSome

/-- Each byte of a crossing plain load runs with the original descriptor walk still in scope,
    including paired loads. -/
theorem memRead2_dataByteCross_normal_or_fault_regs {s : State} {va : BitVec 64}
    {acc : AccessDescriptor} {c : Cfg} {n : Nat}
    (scope : InScope s va acc c) (scopes : ∀ i < n, InScope s (va + BitVec.ofNat 64 i) acc c)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
        (data : DataLoadAcc acc)
    (memory : MemPremises s) (notOrdered : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (width : n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (pair : Bool)
    (misaligned : IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int))
     = false)
    (crosses : ¬ inQuantity16 va n)
    (backing : ∀ i < n, ∀ aligned (t : State), t.regs = s.regs →
      StepInt.CrossingReadMemory s c acc va n t.mem →
      ∀ alt ∈ (translate c (memOf t) (accessOf acc aligned) (va + BitVec.ofNat 64 i)).alts,
        ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ k < 1, isMMIO (pa + k) = false) ∧ pa + 1 ≤ 2 ^ 56 ∧
          ReadBacked 1 pa {t with mem := applyUpdate c.ee t.mem alt.update})
    (entry : ∀ i < n, ∀ t : State, t.regs = s.regs → StepInt.CrossingReadMemory s c acc va n t.mem →
      DataReadAbortEntry t acc) :    (∃ value final, Mem_read__2 va n acc pair false s = .ok value
          final ∧ final.regs = s.regs) ∨
    (∃ final, Mem_read__2 va n acc pair false s = .error (.User (.Error_ExceptionTaken ())) final)
        :=
      by
  have raw := memRead2_byteCross_of_guard scope data memory
    (fun t frame => unalignedFaultsL_run scope data notOrdered memory frame.1) width pair misaligned
        crosses noHalves
    (fun _ _ mem => StepInt.CrossingReadMemory s c acc va n mem) ⟨fun _ _ => rfl, fun _ => id⟩ ?_
  case refine_1 =>
    intro i hi flag t regs stable
    have current := inScope_transport (scopes i hi) regs (stable.1 i hi) stable.2
    have currentMem : MemPremises t :=
      ⟨by rw [regs]; exact memory.lse2, by rw [regs]; exact memory.noMTE2,
        (runVal_regs (alignmentEnforced_det s scope.execEL0) regs).trans memory.noAlignCheck⟩
    rcases memSingleRead_dataChunk_normal_or_fault current (Or.inl rfl) data flag
      (inQuantity16_of_aligned (Or.inl rfl) (by rw [isAligned, Nat.mod_one]; rfl)) currentMem
      (fun on => by rw [notOrdered] at on; cases on) (backing i hi flag t regs stable)
      (entry i hi t regs stable) with normal | fault
    · obtain ⟨value, after, completed, post⟩ := normal
      obtain ⟨sameRegs, sameReads, preserves⟩ := readDataPost_scopeFrame data.data post
      refine Or.inl ⟨value, after, completed, sameRegs.trans regs, ?_, ?_⟩
      · intro j hj
        exact (sameReads _ _).trans (stable.1 j hj)
      · intro address present
        exact preserves address (stable.2 address present)
    · exact Or.inr fault
  rcases raw with ⟨value, final, completed, regs, _⟩ | fault
  · exact Or.inl ⟨value, final, completed, regs⟩
  · exact Or.inr fault

theorem memRead2_dataByteCross_normal_or_fault {s : State} {va : BitVec 64} {acc : AccessDescriptor}
    {c : Cfg} {n : Nat}
    (scope : InScope s va acc c) (scopes : ∀ i < n, InScope s (va + BitVec.ofNat 64 i) acc c)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
        (data : DataLoadAcc acc)
    (memory : MemPremises s) (notOrdered : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (width : n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (pair : Bool)
    (misaligned : IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int))
     = false)
    (crosses : ¬ inQuantity16 va n)
    (backing : ∀ i < n, ∀ aligned (t : State), t.regs = s.regs →
      StepInt.CrossingReadMemory s c acc va n t.mem →
      ∀ alt ∈ (translate c (memOf t) (accessOf acc aligned) (va + BitVec.ofNat 64 i)).alts,
        ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ k < 1, isMMIO (pa + k) = false) ∧ pa + 1 ≤ 2 ^ 56 ∧
          ReadBacked 1 pa {t with mem := applyUpdate c.ee t.mem alt.update})
    (entry : ∀ i < n, ∀ t : State, t.regs = s.regs → StepInt.CrossingReadMemory s c acc va n t.mem →
      DataReadAbortEntry t acc) :    (∃ value final, Mem_read__2 va n acc pair false s = .ok value
          final) ∨
    (∃ final, Mem_read__2 va n acc pair false s = .error (.User (.Error_ExceptionTaken ())) final)
        :=
      by
  rcases memRead2_dataByteCross_normal_or_fault_regs scope scopes noHalves data memory notOrdered
      width pair misaligned crosses backing entry with ⟨value, final, completed, _⟩ | fault
  · exact Or.inl ⟨value, final, completed⟩
  · exact Or.inr fault

theorem memRead2_gprByteCross_normal_or_fault {s : State} {va : BitVec 64} {acc : AccessDescriptor}
    {c : Cfg} {n : Nat}
    (scope : InScope s va acc c) (scopes : ∀ i < n, InScope s (va + BitVec.ofNat 64 i) acc c)
    (gpr : acc.acctype = .AccessType_GPR) (data : DataLoadAcc acc)
    (memory : MemPremises s) (notOrdered : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (width : n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (pair : Bool)
    (misaligned : IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int))
     = false)
    (crosses : ¬ inQuantity16 va n)
    (backing : ∀ i < n, ∀ aligned (t : State), t.regs = s.regs →
      StepInt.CrossingReadMemory s c acc va n t.mem →
      ∀ alt ∈ (translate c (memOf t) (accessOf acc aligned) (va + BitVec.ofNat 64 i)).alts,
        ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ k < 1, isMMIO (pa + k) = false) ∧ pa + 1 ≤ 2 ^ 56 ∧
          ReadBacked 1 pa {t with mem := applyUpdate c.ee t.mem alt.update})
    (entry : ∀ i < n, ∀ t : State, t.regs = s.regs → StepInt.CrossingReadMemory s c acc va n t.mem →
      DataReadAbortEntry t acc) :    (∃ value final, Mem_read__2 va n acc pair false s = .ok value
          final) ∨
    (∃ final, Mem_read__2 va n acc pair false s = .error (.User (.Error_ExceptionTaken ())) final)
        :=
  memRead2_dataByteCross_normal_or_fault scope scopes (by rw [gpr]; rfl) data memory notOrdered
    width pair misaligned crosses backing entry

/-- A plain GPR read across a 16-byte boundary checks each actual model byte.
Successful bytes preserve translation scope for the remaining lanes. -/
theorem memRead_cross_normal_or_fault {s : State} {va : BitVec 64} {acc : AccessDescriptor}
    {c : Cfg} {n : Nat}
    (scope : InScope s va acc c) (scopes : ∀ i < n, InScope s (va + BitVec.ofNat 64 i) acc c)
    (gpr : acc.acctype = .AccessType_GPR) (data : DataLoadAcc acc)
    (memory : MemPremises s) (notOrdered : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (width : n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (crosses : ¬ inQuantity16 va n)
    (backing : ∀ i < n, ∀ aligned (t : State), t.regs = s.regs →
      StepInt.CrossingReadMemory s c acc va n t.mem →
      ∀ alt ∈ (translate c (memOf t) (accessOf acc aligned) (va + BitVec.ofNat 64 i)).alts,
        ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ k < 1, isMMIO (pa + k) = false) ∧ pa + 1 ≤ 2 ^ 56 ∧
          ReadBacked 1 pa {t with mem := applyUpdate c.ee t.mem alt.update})
    (entry : ∀ i < n, ∀ t : State, t.regs = s.regs → StepInt.CrossingReadMemory s c acc va n t.mem →
      DataReadAbortEntry t acc) :
    (∃ value final, Mem_read va n acc s = .ok value final) ∨
    (∃ final, Mem_read va n acc s = .error (.User (.Error_ExceptionTaken ())) final) := by
  have validSize : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16 := .inr width
  have aligned : isAligned va n = false := by
    cases actual : isAligned va n
    · rfl
    · exact False.elim (crosses (inQuantity16_of_aligned validSize actual))
  have misaligned : IsAligned__1 va (n : Int) = false := isAligned1_false va n validSize aligned
  have raw := memRead2_gprByteCross_normal_or_fault scope scopes gpr data memory notOrdered width
    false misaligned crosses backing entry
  have sizeOK : (n == 1 || n == 2 || n == 4 || n == 8 || n == 16) = true := by
    rcases validSize with rfl | rfl | rfl | rfl | rfl <;> rfl
  unfold Mem_read
  rcases raw with ⟨value, final, completed⟩ | ⟨final, fault⟩
  · refine Or.inl ⟨value, final, ?_⟩
    simp only [sizeOK, ArmFull.assert, PreSail.assert, ite_true, pure_bind,
      Functor.map, EStateM.map, completed, Sail.BitVec.castWidth_eq]
  · refine Or.inr ⟨final, ?_⟩
    simp only [sizeOK, ArmFull.assert, PreSail.assert, ite_true, pure_bind, Functor.map,
               EStateM.map, fault]


end IsaWitness.Std.Translate.Proof
