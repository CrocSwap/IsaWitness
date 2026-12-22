/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Memory.MemoryCrossTerminalDefs
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LoadCross
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.StoreCross
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.MemoryStoreTerminal
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LoadCross
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.StoreCross
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LoadData
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.MemReadCross
public import IsaWitness.ModelIface.Arch.Interface.Defs.Debug.Defs.OffStmt
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.OffStmt
public import IsaWitness.Arch.Interface.Exception.Drive
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Feat
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Drive
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Entry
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
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.LoadSingle
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.LoadSingle
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.StoreCross
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.StoreLocal
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.StoreLocal
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.StorePair
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.StoreProof
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.StoreUnaligned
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
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Det
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Draws
public import IsaWitness.ModelIface.Core.Tools.Quiet
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Endian
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Facts
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.L2.AFDB
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.L2.Igp
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.L2.Loop
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.L2.Pre
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.L2.S1Top
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.L2.Tail
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.L2.TopAddr
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.L2.TopFrame
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.L2.TopFull
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Props
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.PropsWalk
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Run
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Wf
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Wf
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.WpDet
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
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.AccDescAtomicEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Atomic
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Exclusive
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.GcsPush
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.MemStep
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.MpamEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Security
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
open IsaWitness.Std.Translate.Proof.StepInt


theorem normalOrTakenWith_bind {terminal : State → Prop} {α β : Type} {act : SailM α} {s : State}
    {next : α → SailM β} {P : α → State → Prop} {Q : β → State → Prop}
    (first : NormalOrTakenWith terminal act s P)
    (rest : ∀ a t, P a t → NormalOrTakenWith terminal (next a) t Q) :
    NormalOrTakenWith terminal (act >>= next) s Q := by
  rcases first with ⟨a, t, completed, p⟩ | ⟨t, taken, terminalAt⟩
  · rcases rest a t p with ⟨b, u, after, q⟩ | ⟨u, after, terminalAt⟩
    · exact Or.inl ⟨b, u, (bind_okS completed).trans after, q⟩
    · exact Or.inr ⟨u, (bind_okS completed).trans after, terminalAt⟩
  · exact Or.inr ⟨t, by simp only [bind, EStateM.bind, taken], terminalAt⟩


theorem normalOrTakenWith_of_run {terminal : State → Prop} {α : Type} {act : SailM α} {s : State}
    {P : α → State → Prop}
    (checked : Runs act s P) : NormalOrTakenWith terminal act s P :=
  Or.inl checked


private theorem normalOrTakenWith_forIn {terminal : State → Prop} {β : Type} (first size : Nat)
    (body : Int → β → SailM (ForInStep β))
    (Inv : Nat → β → State → Prop)
    (hstep : ∀ (i : Nat), first ≤ i → i < first + size → ∀ b t, Inv i b t →
      NormalOrTakenWith terminal (body i b) t (fun r t' => ∃ b', r = .yield b' ∧ Inv (i + 1) b' t'))
    (init : β) (s : State) (h0 : Inv first init s) {r : IntRange}
        (hr : r = RangeFold.boundsFrom first size) :
    NormalOrTakenWith terminal (forIn (m := SailM) r init body) s
        (fun b t => Inv (first + size) b t) := by
  subst hr
  have aux (remaining start : Nat) (hs : first ≤ start) (h : start + remaining = first + size)
      (b : β) (t : State)
      (modular : (↑start - (RangeFold.boundsFrom first size).start) %
       (RangeFold.boundsFrom first size).step = 0)
      (hI : Inv start b t) :
      NormalOrTakenWith terminal (IntRange.forIn'.loop (RangeFold.boundsFrom first size)
                                  (fun i _ b => body i b) b start modular) t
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
      refine normalOrTakenWith_bind (hstep start hs (by omega) b t hI) fun r t' h => ?_
      obtain ⟨b', rfl, hI'⟩ := h
      exact ih (start + 1) (by omega) (by omega) b' t' (by simp [RangeFold.boundsFrom]) hI'
  exact aux size first (Nat.le_refl _) rfl init s (by simp [RangeFold.boundsFrom]) h0


omit [IsaWitness.ModelIface.Step.StepFacts] in
/-- Updating the next byte preserves precisely the prefix used by the crossing read. -/
private theorem putReadByte (Byte : Nat → BitVec 8 → Prop) {w i : Nat} {x : BitVec w}
    (p : ∀ j < i, Byte j (x.extractLsb' (8 * j) 8))
    (bound : 8 * i + 8 ≤ w) {b : BitVec 8} (byte : Byte i b)
    {hi lo : Nat} (h : hi = 8 * i + 7) (l : lo = 8 * i) :
    ∀ j < i + 1, Byte j ((Sail.BitVec.updateSubrange x hi lo
      (Sail.BitVec.castWidth b)).extractLsb' (8 * j) 8) := by
  subst hi lo
  intro j hj
  have eq : (Sail.BitVec.updateSubrange x (8 * i + 7) (8 * i)
      (Sail.BitVec.castWidth b)).extractLsb' (8 * j) 8 =
      if j = i then b else x.extractLsb' (8 * j) 8 := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    have fit : 8 * j + k < w := by omega
    have len : 8 * i + 7 - 8 * i + 1 = 8 := by omega
    unfold Sail.BitVec.updateSubrange Sail.BitVec.updateSubrange'
    split
    · subst j
      have shift : decide (8 * i + k < 8 * i) = false := decide_eq_false (by omega)
      have cast : ∀ {n : Nat} (a : BitVec n) {m : Nat} (_ : n = m),
          (Sail.BitVec.castWidth (m := m) a).getLsbD k = a.getLsbD k := by
        intro n a m h
        subst m
        simp [Sail.BitVec.castWidth]
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and,
        BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
        BitVec.getLsbD_allOnes, shift, show 8 * i + k - 8 * i = k by omega,
        cast b len.symm]
      simp [hk, fit, show k < w by omega]
    · have earlier : 8 * j + k < 8 * i := by omega
      simp (disch := omega) [earlier]
  rw [eq]
  split
  · subst j; exact byte
  · exact p j (by omega)


/-- Track the completed byte prefix through each possible data abort. On a little-endian
success the extracted bytes satisfy the very same per-lane predicate. -/
theorem memRead2_byteCross_indexed {terminal : Nat → State → Prop} {s : State}
    {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg} {n : Nat}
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
    (Byte : Nat → BitVec 8 → Prop)
    (lane : ∀ i < n, ∀ (aligned : Bool) (t : State), t.regs = s.regs →
      Valid i t.regs t.mem →
      NormalOrTakenWith (terminal i) (AArch64_MemSingle_read (va + BitVec.ofNat 64 i) 1 acc aligned) t
        (fun x u => u.regs = s.regs ∧ Valid (i + 1) u.regs u.mem ∧ Byte i x)) :
    NormalOrTakenWith (fun u => ∃ i < n, terminal i u ∧ ∃ bytes : BitVec (n * 8),
        ∀ j < i, Byte j (bytes.extractLsb' (8 * j) 8))
      (Mem_read__2 va n acc pair false) s
      (fun x t => t.regs = s.regs ∧ Valid n t.regs t.mem ∧
        (runVal (BigEndian acc.acctype) s = some false →
          ∀ j < n, Byte j (x.extractLsb' (8 * j) 8))) := by
  have read (i : Nat) (hi : i < n) (aligned : Bool) (t : State) (regs : t.regs = s.regs)
      (valid : Valid i t.regs t.mem) (bytes : BitVec (n * 8))
      (prior : ∀ j < i, Byte j (bytes.extractLsb' (8 * j) 8)) :
      NormalOrTakenWith (fun u => ∃ k < n, terminal k u ∧ ∃ b : BitVec (n * 8),
          ∀ j < k, Byte j (b.extractLsb' (8 * j) 8))
        (AArch64_MemSingle_read (va + BitVec.ofNat 64 i) 1 acc aligned) t
        (fun x u => u.regs = s.regs ∧ Valid (i + 1) u.regs u.mem ∧ Byte i x) := by
    rcases lane i hi aligned t regs valid with ok | ⟨u, err, stop⟩
    · exact .inl ok
    · exact .inr ⟨u, err, i, hi, stop, bytes, prior⟩
  unfold Mem_read__2
  dsimp only
  simp only [Bool.false_eq_true, ite_false, misaligned, Bool.not_false, noHalves]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.frameOk (FrameOk.bind (FrameOk.occ 1640) (fun label => FrameOk.undefConstraint label))
      (fun _ _ frame => frame))) fun _ t frame => ?_
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.frameOk (FrameOk.bind (FrameOk.occ 1641)
      (fun label => FrameOk.map (Sail.BitVec.castWidth (m := n * 8))
        (FrameOk.undefBvAt label (Sail.Int.toNatChecked ((n : Int) * 8)))))
      (fun _ _ frame => frame))) fun seed u next => ?_
  have prefixFrame := frame.trans next
  simp only [ite_true]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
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
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (⟨false, cut, query, rfl,
      rfl⟩ : Runs (do if ← HaveLSE2Ext () then AllInAlignedQuantity va n 16 else pure false)
      cut (fun b u => b = false ∧ u = cut))) fun b after h => ?_
  obtain ⟨rfl, stateEq⟩ := h
  subst after
  simp only [Bool.false_eq_true, ite_false, Bool.and_false]
  rw [bind_assoc]
  refine normalOrTakenWith_bind
      (normalOrTakenWith_of_run (Runs.assert (s := cut) (P := fun _ t => t = cut) (by
    rcases width with rfl | rfl | rfl | rfl <;> rfl) rfl)) fun _ u same => ?_
  subst u
  rw [bind_assoc]
  refine normalOrTakenWith_bind
      (normalOrTakenWith_of_run (Runs.assert (s := cut) (P := fun _ t => t = cut) (by
    rcases width with rfl | rfl | rfl | rfl <;> rfl) rfl)) fun _ u same => ?_
  subst u
  try rw [bind_assoc]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.frameOk (FrameOk.bind (FrameOk.occ 1642)
      (fun label => FrameOk.map _ (FrameOk.undefBV label _))) (fun _ _ f => f))) fun _ u f1 => ?_
  try rw [bind_assoc]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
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
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (⟨false, w, highFirst, rfl, rfl⟩ : Runs (do
      let _ ← HaveLRCPC3Ext (); pure false) w
      (fun b u => b = false ∧ u = w))) fun b out hb => ?_
  obtain ⟨rfl, outEq⟩ := hb
  subst out
  simp only [Bool.false_eq_true, ite_false]
  have first := read 0 (by omega) false w ready.1
    (by rw [ready.1, ready.2.1]; exact initial) seed (fun _ h => (Nat.not_lt_zero _ h).elim)
  simp only [BitVec.add_zero] at first
  try rw [bind_assoc]
  refine normalOrTakenWith_bind first fun byte u hu => ?_
  obtain ⟨regs, valid, firstByte⟩ := hu
  obtain ⟨draw, devPage⟩ := devpage2_run u
  try rw [bind_assoc]
  refine normalOrTakenWith_bind
      (normalOrTakenWith_of_run (⟨_, bumpState 1195 u, devPage, rfl, rfl⟩ :
      Runs (ConstrainUnpredictable .Unpredictable_DEVPAGE2) u
        (fun choice t => choice = (if Sail.Int.toNatChecked draw == 0 then .Constraint_FAULT else
                                   .Constraint_NONE) ∧
          t = bumpState 1195 u))) fun choice after post => ?_
  obtain ⟨rfl, same⟩ := post
  subst after
  try rw [bind_assoc]
  refine normalOrTakenWith_bind
      (normalOrTakenWith_of_run (Runs.assert (P := fun _ t => t = bumpState 1195 u) (by
          split <;> rfl) rfl)) fun _ after same => ?_
  subst after
  try rw [bind_assoc]
  refine normalOrTakenWith_bind
    (normalOrTakenWith_forIn 1 (n - 1) _ (fun i (b : BitVec (n * 8)) t =>
      t.regs = s.regs ∧ Valid i t.regs t.mem ∧ ∀ j < i, Byte j (b.extractLsb' (8 * j) 8))
      ?_ _ (bumpState 1195 u) ⟨regs, valid, ?_⟩ ?_) fun value final after => ?_
  · intro i lower upper bytes state post
    simp only [addInt_natCast]
    try rw [bind_assoc]
    refine normalOrTakenWith_bind
      (read i (by omega) _ state post.1 post.2.1 bytes post.2.2) fun next endState effect => ?_
    refine Or.inl ⟨_, _, rfl, _, rfl, effect.1, effect.2.1,
      putReadByte Byte post.2.2 (by omega) effect.2.2 ?_ ?_⟩
    · unfold Sail.Int.toNatChecked; rw [ite_eq_left (by omega)]; omega
    · unfold Sail.Int.toNatChecked; rw [ite_eq_left (by omega)]; omega
  · have init := putReadByte Byte (x := seed) (i := 0)
      (fun _ h => (Nat.not_lt_zero _ h).elim) (by omega) firstByte (hi := 7) (lo := 0) rfl rfl
    simpa only [Sail.BitVec.castWidth_eq] using init
  · unfold Sail.Int.toNatChecked
    rw [ite_eq_left (by omega)]
    simp [RangeFold.boundsFrom]
    omega
  · have endpoint : 1 + (n - 1) = n := by omega
    rw [endpoint] at after
    rw [data.be]
    simp only [pure_bind]
    have be := LdstKit.bigEndian_run final (by rw [after.1]; exact scope.execEL0)
      (by rw [after.1]; exact scope.aarch64) (by rw [after.1]; exact scope.noA32)
      (by rw [after.1]; exact scope.aa64el0)
    refine normalOrTakenWith_bind (normalOrTakenWith_of_run
      (⟨_, _, be, rfl, rfl⟩ : Runs (BigEndian .AccessType_GPR) final
        (fun b t => b = LdstKit.bigEnd final.regs ∧ t = LdstKit.BigEnd.bigEndState final)))
      fun b endState same => ?_
    obtain ⟨rfl, rfl⟩ := same
    have frame := frame_bigEndState final
    refine Or.inl ⟨_, _, rfl, frame.1.trans after.1,
      by rw [frame.1, frame.2.1]; exact after.2.1, ?_⟩
    intro little
    unfold runVal at little
    rw [LdstKit.bigEndian_run s scope.execEL0 scope.aarch64 scope.noA32 scope.aa64el0] at little
    have hbe : LdstKit.bigEnd s.regs = false := Option.some.inj little
    simpa only [after.1, hbe, Bool.false_eq_true, ite_false, Sail.BitVec.castWidth_eq] using after.2.2


theorem memRead2_byteCross_of_guard_with_terminal {terminal : State → Prop} {s : State}
    {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg} {n : Nat}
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
      NormalOrTakenWith terminal (AArch64_MemSingle_read (va + BitVec.ofNat 64 i) 1 acc aligned) t
        (fun _ u => u.regs = s.regs ∧ Valid (i + 1) u.regs u.mem)) :
    NormalOrTakenWith terminal (Mem_read__2 va n acc pair false) s
      (fun _ t => t.regs = s.regs ∧ Valid n t.regs t.mem) := by
  have one (i : Nat) (hi : i < n) (aligned : Bool) (t : State) (regs : t.regs = s.regs)
      (valid : Valid i t.regs t.mem) :
      NormalOrTakenWith terminal (AArch64_MemSingle_read (va + BitVec.ofNat 64 i) 1 acc aligned) t
        (fun _ u => u.regs = s.regs ∧ Valid (i + 1) u.regs u.mem ∧ True) := by
    rcases lane i hi aligned t regs valid with ⟨x, u, ok, r, v⟩ | stop
    · exact .inl ⟨x, u, ok, r, v, trivial⟩
    · exact .inr stop
  rcases memRead2_byteCross_indexed (terminal := fun _ => terminal) scope data memory guard width
      pair misaligned crosses noHalves Valid initial (fun _ _ => True) one with
    ⟨x, u, ok, r, v, _⟩ | ⟨u, err, _, _, stop, _⟩
  · exact .inl ⟨x, u, ok, r, v⟩
  · exact .inr ⟨u, err, stop⟩


theorem memRead2_dataByteCross_normal_or_fault_regs_with_terminal {terminal : State → Prop}
    {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg} {n : Nat}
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
      CrossingReadMemory s c acc va n t.mem →
      ∀ alt ∈ (translate c (memOf t) (accessOf acc aligned) (va + BitVec.ofNat 64 i)).alts,
        ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ k < 1, isMMIO (pa + k) = false) ∧ pa + 1 ≤ 2 ^ 56 ∧
          ReadBacked 1 pa {t with mem := applyUpdate c.ee t.mem alt.update})
    (entry : ∀ i < n, ∀ t : State, t.regs = s.regs → CrossingReadMemory s c acc va n t.mem →
      DataAbortEntryWith terminal t acc) :    (∃ value final, Mem_read__2 va n acc pair false s =
          .ok value final ∧ final.regs = s.regs) ∨
    (∃ final, Mem_read__2 va n acc pair false s = .error (.User (.Error_ExceptionTaken ())) final ∧
     terminal final) :=
      by
  have raw := memRead2_byteCross_of_guard_with_terminal (terminal := terminal) scope data memory
    (fun t frame => unalignedFaultsL_run scope data notOrdered memory frame.1) width pair misaligned
        crosses noHalves
    (fun _ _ mem => CrossingReadMemory s c acc va n mem) ⟨fun _ _ => rfl, fun _ => id⟩ ?_
  case refine_1 =>
    intro i hi flag t regs stable
    have current := inScope_transport (scopes i hi) regs (stable.1 i hi) stable.2
    have currentMem : MemPremises t :=
      ⟨by rw [regs]; exact memory.lse2, by rw [regs]; exact memory.noMTE2,
        (runVal_regs (alignmentEnforced_det s scope.execEL0) regs).trans memory.noAlignCheck⟩
    rcases memSingleRead_dataChunk_normal_or_fault_with_terminal current (Or.inl rfl) data flag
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


private theorem storeChunk_normal_or_fault_with_terminal {terminal : State → Prop} {t : State}
    {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope t va acc c) (store : StoreAcc acc)
    (aligned : Bool) (value : BitVec 8)
    (lse : featureAt t.regs .FEAT_LSE2 = true) (mte : featureAt t.regs .FEAT_MTE2 = false)
    (ram : ∀ alt ∈ (translate c (memOf t) (accessOf acc aligned) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp → isMMIO pa = false ∧ pa + 1 ≤ 2 ^ 56)
    (entry : DataAbortEntryWith terminal t acc) :
    NormalOrTakenWith terminal (AArch64_MemSingle_set va 1 acc aligned value) t
      (fun _ u => StorePost t (translate c (memOf t) (accessOf acc aligned) va) c.ee 1
        (Sail.BitVec.castWidth value) u) := by
  have data : (accessOf acc aligned).fetch = false := by unfold accessOf; rcases store.gpr with
      kind | kind <;> rw [kind] <;> rfl
  have quantity : inQuantity16 va 1 := inQuantity16_of (by omega) (by omega)
  unfold AArch64_MemSingle_set
  dsimp only
  rcases dataTranslation_cases c (memOf t) (accessOf acc aligned) va data with
    ⟨alt, pa, attrs, ng, gp, singleton, outcome⟩ | faults
  · have chunks : ∀ selected ∈ (translate c (memOf t) (accessOf acc aligned) va).alts,
        ∃ pa attrs ng gp, selected.outcome = .ok pa attrs ng gp ∧
          (∀ i < 1, isMMIO (pa + i) = false) ∧ pa + 1 ≤ 2 ^ 56 := by
      intro selected member
      rw [singleton, List.mem_singleton] at member
      subst selected
      obtain ⟨ordinary, bound⟩ := ram alt (by rw [singleton]; exact List.mem_singleton_self _) pa
          attrs ng gp outcome
      exact ⟨pa, attrs, ng, gp, outcome, fun i hi => by rw [show i = 0 by omega,
                                                            Nat.add_zero]; exact ordinary, bound⟩
    exact normalOrTakenWith_of_run (by simpa only [Sail.BitVec.castWidth_eq] using (
      storeSingle_run aligned value scope store lse mte (.inl rfl) quantity chunks))
  · exact Or.inr
      (memSingleSet_fault_taken_with_terminal terminal t va 1 acc aligned false value (.inl rfl)
          quantity
      lse mte (translateData_fault_taken_with_terminal scope store.gpr aligned faults entry))


theorem memSet2_byteCross_indexed {terminal : State → Prop} {s : State}
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    {c : Cfg} (scope : InScope s va acc c)
        (dataEndian : BigEndian acc.acctype = BigEndian .AccessType_GPR)
    (memory : MemPremises s)
    (guard : ∀ t, Frame s t → Runs (AArch64_UnalignedAccessFaults acc va n) t
      (fun b u => b = false ∧ Frame t u))
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
        (v : BitVec (n * 8))
    (width : n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (pair : Bool)
    (unaligned : IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int))
     = false) (crosses : ¬ inQuantity16 va n)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (Stable : Nat → State → Prop) (initial : Stable 0 s)
    (stableFrame : ∀ a b i, Frame a b → Stable i a → Stable i b)
    (stableBump : ∀ (k : Nat) a i, Stable i a → Stable i (bumpState k a))
    (lane : ∀ i < n, ∀ (aligned : Bool) (value : BitVec 8) (t : State), t.regs = s.regs →
      Stable i t → value.extractLsb' 0 8 = v.extractLsb' (8 * i) 8 →
      NormalOrTakenWith terminal (AArch64_MemSingle_set (va + BitVec.ofNat 64 i) 1 acc aligned
        value) t
        (fun _ u => u.regs = s.regs ∧ Stable (i+1) u)) :
    NormalOrTakenWith terminal (Mem_set__2 va n acc pair false v) s (fun _ t => t.regs = s.regs ∧
      Stable (1+(n-1)) t) := by
  have hbe : LdstKit.bigEnd s.regs = false := by
    rw [dataEndian] at little
    unfold runVal at little
    rw [LdstKit.bigEndian_run s scope.execEL0 scope.aarch64 scope.noA32 scope.aa64el0] at little
    exact Option.some.inj little
  unfold Mem_set__2
  dsimp only
  simp only [Bool.false_eq_true, ite_false, noHalves, unaligned, Bool.not_false, ite_true]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.frameOk (FrameOk.bind (FrameOk.occ 1646) (fun label => FrameOk.undefConstraint label))
      (fun _ _ frame => frame))) fun _ t frame => ?_
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.frameOk (FrameOk.bind (FrameOk.occ 1647) (fun label => FrameOk.undefBool label))
      (fun _ _ draw => draw))) fun _ u draw => ?_
  have init := frame.trans draw
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run (guard u init))
    fun _ before alignPost => ?_
  obtain ⟨rfl, alignFrame⟩ := alignPost
  simp only [Bool.false_eq_true, ite_false, pure_bind]
  have checked := init.trans alignFrame
  rw [dataEndian]
  have endian := LdstKit.bigEndian_run before
    (by rw [checked.1]; exact scope.execEL0) (by rw [checked.1]; exact scope.aarch64)
    (by rw [checked.1]; exact scope.noA32) (by rw [checked.1]; exact scope.aa64el0)
  have littleAt : LdstKit.bigEnd before.regs = false := by rw [checked.1]; exact hbe
  rw [littleAt] at endian
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (⟨false, LdstKit.BigEnd.bigEndState before, endian, rfl, rfl⟩ :
      Runs (BigEndian .AccessType_GPR) before (fun big t => big = false ∧ t =
          LdstKit.BigEnd.bigEndState
                                               before)))
    fun _ endianState endianPost => ?_
  obtain ⟨rfl, rfl⟩ := endianPost
  simp only [Bool.false_eq_true, ite_false, pure_bind]
  let atStore := LdstKit.BigEnd.bigEndState before
  have total := checked.trans (frame_bigEndState before)
  have lseOn : HaveLSE2Ext () atStore = .ok true atStore := by
    rw [HaveLSE2Ext, feature_run, total.1, memory.lse2]
  have n16 : ((n : Int) ≤b 16) = true := by
    rcases width with rfl | rfl | rfl | rfl <;> rfl
  have quantityFalse :
      (Align_bits (BitVec.subInt (BitVec.addInt va (n : Int)) 1) 16 == Align_bits va 16) = false :=
    by
    unfold inQuantity16 at crosses
    simpa using crosses
  have query :
      (do if ← HaveLSE2Ext () then AllInAlignedQuantity va n 16 else pure false : SailM Bool)
      atStore = .ok false atStore := by
    rw [bind_okS lseOn]
    simp only [ite_true]
    unfold AllInAlignedQuantity
    rw [bind_okS (show ArmFull.assert ((n : Int) ≤b 16) _ atStore = .ok () atStore by
        rw [n16]; rfl)]
    rw [quantityFalse]
    rfl
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (⟨false, atStore, query, rfl,
      rfl⟩ : Runs (do if ← HaveLSE2Ext () then AllInAlignedQuantity va n 16 else pure false)
      atStore (fun quantity state => quantity = false ∧ state = atStore))) fun _ state tested => ?_
  obtain ⟨rfl, rfl⟩ := tested
  simp only [Bool.false_eq_true, ite_false, Bool.and_false]
  have sizeOk : ArmFull.assert (n >b 1) "sail-inputs/03-v8_base.sail:28314.23-28314.24" atStore =
      .ok () atStore := by rcases width with rfl | rfl | rfl | rfl <;> rfl
  try rw [bind_assoc]
  refine normalOrTakenWith_bind
      (normalOrTakenWith_of_run (Runs.ofOk (P := fun _ t => t = atStore) sizeOk rfl)) fun _ state
          same => ?_
  subst state
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.frameOk (FrameOk.occ 1648) (fun _ _ f => f))) fun label w f1 => ?_
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.frameOk (FrameOk.map _ (FrameOk.undefBV label _)) (fun _ _ f => f))) fun _ v1 f2 => ?_
  try rw [bind_assoc]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.frameOk (FrameOk.occ 1649) (fun _ _ f => f))) fun label v2 f3 => ?_
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.frameOk (FrameOk.map _ (FrameOk.undefBV label _)) (fun _ _ f => f))) fun _ ready f4 => ?_
  have readyFrame := ((total.trans f1).trans f2).trans (f3.trans f4)
  have lrcpc : HaveLRCPC3Ext () ready = .ok (featureAt ready.regs .FEAT_LRCPC3) ready := by
    rw [HaveLRCPC3Ext, feature_run]
  have highFirst : (do let _ ← HaveLRCPC3Ext (); pure false : SailM Bool) ready = .ok false ready :=
      by
    rw [bind_okS lrcpc]
    rfl
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (⟨false, ready, highFirst, rfl, rfl⟩ : Runs
      (do let _ ← HaveLRCPC3Ext (); pure false) ready
      (fun high state => high = false ∧ state = ready))) fun _ state determined => ?_
  obtain ⟨rfl, same⟩ := determined
  subst state
  simp only [Bool.false_eq_true, ite_false]
  have first := lane 0 (by omega) false (Sail.BitVec.extractLsb v 7 0) ready readyFrame.1
    (stableFrame _ _ 0 readyFrame initial) (byte_extract v 7 0 0 (by decide))
  simp only [BitVec.add_zero] at first
  try rw [bind_assoc]
  refine normalOrTakenWith_bind first fun _ u memoryPost => ?_
  obtain ⟨regs, stable⟩ := memoryPost
  obtain ⟨draw, devPage⟩ := devpage2_run u
  try rw [bind_assoc]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (⟨_, bumpState 1195 u, devPage, rfl, rfl⟩ :
      Runs (ConstrainUnpredictable .Unpredictable_DEVPAGE2) u
        (fun choice t => choice = (if Sail.Int.toNatChecked draw == 0 then
                                   Constraint.Constraint_FAULT else Constraint.Constraint_NONE) ∧
          t = bumpState 1195 u))) fun _ after determined => ?_
  obtain ⟨rfl, same⟩ := determined
  subst after
  have allowed : ArmFull.assert
      (((if Sail.Int.toNatChecked draw == 0 then Constraint.Constraint_FAULT else
         Constraint.Constraint_NONE) == Constraint.Constraint_FAULT) ||
        ((if Sail.Int.toNatChecked draw == 0 then Constraint.Constraint_FAULT else
          Constraint.Constraint_NONE) == Constraint.Constraint_NONE))
      "sail-inputs/03-v8_base.sail:28329.63-28329.64" (bumpState 1195 u) = .ok () (bumpState 1195 u)
          :=
        by
    split <;> rfl
  try rw [bind_assoc]
  refine normalOrTakenWith_bind
      (normalOrTakenWith_of_run (Runs.ofOk (P := fun _ t => t = bumpState 1195 u) allowed rfl)) fun
          _ state same => ?_
  subst state
  try rw [bind_assoc]
  refine normalOrTakenWith_bind
    (normalOrTakenWith_forIn 1 (n - 1) _ (fun i (_ : Unit) t => t.regs = s.regs ∧ Stable i t)
      ?_ () (bumpState 1195 u) ⟨regs, stableBump 1195 u 1 stable⟩ ?_) fun _ final after => ?_
  · intro i lower upper _ state post
    simp only [addInt_natCast]
    try rw [bind_assoc]
    refine normalOrTakenWith_bind (lane i (by omega) _ _ state post.1 post.2
      ((byte_eq v i).trans (extractLsb'_castWidth (Nat.mul_comm _ _) v _))) fun _ endState effect =>
        ?_
    exact Or.inl ⟨_, _, rfl, (), rfl, effect⟩
  · simp [RangeFold.boundsFrom]
    omega
  · exact Or.inl ⟨(), final, rfl, after⟩


theorem memSet2_byteCross_of_guard_with_terminal {terminal : State → Prop} {s : State}
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    {c : Cfg} (scope : InScope s va acc c)
        (dataEndian : BigEndian acc.acctype = BigEndian .AccessType_GPR)
    (memory : MemPremises s)
    (guard : ∀ t, Frame s t → Runs (AArch64_UnalignedAccessFaults acc va n) t
      (fun b u => b = false ∧ Frame t u))
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
        (v : BitVec (n * 8))
    (width : n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (pair : Bool)
    (unaligned : IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int))
     = false) (crosses : ¬ inQuantity16 va n)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (Stable : Std.ExtHashMap Nat (BitVec 8) → Prop) (initial : Stable s.mem)
    (lane : ∀ i < n, ∀ (aligned : Bool) (value : BitVec 8) (t : State), t.regs = s.regs →
      Stable t.mem →
      NormalOrTakenWith terminal
          (AArch64_MemSingle_set (va + BitVec.ofNat 64 i) 1 acc aligned value) t
        (fun _ u => u.regs = s.regs ∧ Stable u.mem)) :
    NormalOrTakenWith terminal (Mem_set__2 va n acc pair false v) s
        (fun _ t => t.regs = s.regs ∧ Stable t.mem) :=
      by
  exact memSet2_byteCross_indexed scope dataEndian memory guard noHalves v width pair
    unaligned crosses little (fun _ u => Stable u.mem) initial
    (fun _ _ _ fr h => by rw [fr.2.1]; exact h)
    (fun _ _ _ h => h)
    (fun i hi flag val t regs stable _ => lane i hi flag val t regs stable)


theorem memSet2_dataByteCross_normal_or_fault_regs_with_terminal {terminal : State → Prop}
    {s : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    {c : Cfg} (scope : InScope s va acc c)
        (scopes : ∀ i < n, InScope s (va + BitVec.ofNat 64 i) acc c)
    (store : StoreAcc acc) (memory : MemPremises s)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (value : BitVec (n * 8)) (width : n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (pair : Bool)
    (misaligned : IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int))
     = false)
    (crosses : ¬ inQuantity16 va n) (little : runVal (BigEndian acc.acctype) s = some false)
    (ram : ∀ i < n, ∀ aligned (t : State), t.regs = s.regs → CrossingReadMemory s c acc va n t.mem →
      ∀ alt ∈ (translate c (memOf t) (accessOf acc aligned) (va + BitVec.ofNat 64 i)).alts,
        ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
          isMMIO pa = false ∧ pa + 1 ≤ 2 ^ 56 ∧
          ∀ j < n, ∀ a ∈ (translate c (memOf s) (accessOf acc true) (va + BitVec.ofNat 64 j)).reads,
            ∀ k < 8, pa ≠ a + k)
    (entry : ∀ t, t.regs = s.regs → DataAbortEntryWith terminal t acc) :
    (∃ final, Mem_set__2 va n acc pair false value s = .ok () final ∧ final.regs = s.regs) ∨
      ∃ final, Mem_set__2 va n acc pair false value s = .error (.User (.Error_ExceptionTaken ()))
          final ∧ terminal final :=
        by
  have raw := memSet2_byteCross_of_guard_with_terminal (terminal := terminal) scope store.be memory
    (fun t frame => unalignedFaults_run scope store memory frame.1) noHalves value width
    pair misaligned crosses little
    (CrossingReadMemory s c acc va n) ⟨fun _ _ => rfl, fun _ => id⟩ ?_
  case refine_1 =>
    intro i hi flag byte t regs stable
    have here := inScope_transport (scopes i hi) regs (stable.1 i hi) stable.2
    have result := storeChunk_normal_or_fault_with_terminal here store flag byte
      (by rw [regs]; exact memory.lse2) (by rw [regs]; exact memory.noMTE2)
      (fun alt member pa attrs ng gp outcome => by
        obtain ⟨ordinary, bound, _⟩ := ram i hi flag t regs stable alt member pa attrs ng gp outcome
        exact ⟨ordinary, bound⟩) (entry t regs)
    rcases result with ⟨_, final, completed, post⟩ | fault
    · have future j (hj : j < n) :=
      storeDataPost_scopeFrame store.gpr flag (Sail.BitVec.castWidth byte) post
        (va + BitVec.ofNat 64 j) (accessOf acc true) (by
          intro alt member pa attrs ng gp outcome a found byte index k hk
          have zero : byte = 0 := by omega
          simpa only [zero, Nat.add_zero] using
            (ram i hi flag t regs stable alt member pa attrs ng gp outcome).2.2 j hj a
              (by rw [← stable.1 j hj]; exact found) k hk)
      have ⟨sameRegs, _, present⟩ := future i hi
      refine Or.inl ⟨_, final, completed, sameRegs.trans regs, ?_, ?_⟩
      · intro j hj
        exact ((future j hj).2.1).trans (stable.1 j hj)
      · exact fun a initial => present a (stable.2 a initial)
    · exact Or.inr fault
  rcases raw with ⟨_, final, completed, regs, _⟩ | fault
  · exact Or.inl ⟨final, completed, regs⟩
  · exact Or.inr fault


end IsaWitness.Std.Translate.Proof
end
