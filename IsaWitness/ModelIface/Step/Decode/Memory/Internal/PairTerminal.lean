/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.PairQuantity
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.PairAlignedCross
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.MemoryCrossTerminal
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.PairQuantity
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.PairAlignedCross
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.MemoryCrossTerminal
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LoadData
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.StoreData
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.MemReadPair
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
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.MemReadPair
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreLocal
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreProof
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreStmt
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.LoadSingle
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Internal.LoadSingle
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.ReadPlanCore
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
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreCross
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StoreCross
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StoreOrd
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StorePairU
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Mem.Store IsaWitness.Std.Regime
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)
namespace IsaWitness.Std.Translate.Proof
set_option autoImplicit false

theorem memRead2_pair_quantity_normal_or_fault_with_terminal {terminal : State → Prop} {s : State}
    {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg} (scope : InScope s va acc c) (data : DataLoadAcc acc)
    (gpr : acc.acctype = .AccessType_GPR)
    (unordered : (acc.acqsc || acc.acqpc || acc.relsc) = false) (memory : MemPremises s)
    (width : n = 8 ∨ n = 16) (quantity : inQuantity16 va n)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (ram : ∀ alt ∈ (translate c (memOf s) (accessOf acc (isAligned va (n / 2))) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
          ReadBacked n pa {s with mem := applyUpdate c.ee s.mem alt.update})
    (entry : DataAbortEntryWith terminal s acc) :
    (∃ value final, Mem_read__2 va n acc true false s = .ok value final ∧ final.regs = s.regs) ∨
      ∃ final, Mem_read__2 va n acc true false s = .error (.User (.Error_ExceptionTaken ())) final ∧
          terminal final :=
        by
  have size : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16 := by omega
  have notFetch : (accessOf acc (isAligned va (n / 2))).fetch = false := by
      unfold accessOf; rw [gpr]; rfl
  rcases dataTranslation_cases c (memOf s) (accessOf acc (isAligned va (n / 2))) va notFetch with
    ⟨alt, pa, attrs, ng, gp, singleton, outcome⟩ | faults
  · have noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false := by
      rw [gpr]; rfl
    have chunks : ∀ selected ∈
        (translate c (memOf s) (accessOf acc (isAligned va (n / 2))) va).alts,
        ∃ pa attrs ng gp, selected.outcome = .ok pa attrs ng gp ∧
          (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
            ∀ i < n, ((applyUpdate c.ee s.mem selected.update).get? (pa + i)).isSome := by
      intro selected member
      rw [singleton, List.mem_singleton] at member
      subst selected
      obtain ⟨ordinary, wrap, bytes⟩ := ram alt (by rw [singleton]; exact List.mem_singleton_self _)
          pa attrs ng gp outcome
      exact ⟨pa, attrs, ng, gp, outcome, ordinary, wrap,
             fun i hi => Option.isSome_iff_exists.mpr (bytes i hi)⟩
    obtain ⟨value, final, completed, post⟩ :=
      memRead2_quantity_run (pair := true) (hi := false) scope data memory
      size (fun _ => width) quantity (aligned := isAligned va (n / 2)) rfl noHalves little chunks
      (by rw [unordered]; intro impossible; cases impossible)
    obtain ⟨_, _, _, _, _, _, _, regs, _⟩ := post
    exact Or.inl ⟨value, final, completed, regs⟩
  · refine Or.inr
      (memRead2_data_quantity_fault_taken_with_terminal memory size (by rw [gpr]; rfl) true ?_
          quantity ?_)
    · intro t frame
      simpa only [ite_true, pairAlign width] using
        (readAlignGate scope data memory frame.1 (n := n) (va := va)
          (aligned := isAligned va (n / 2)) (by rw [unordered]; intro h; cases h))
    · simpa only [ite_true, pairAlign width] using
        (translateData_fault_taken_with_terminal (n := n) scope (.inl gpr) (isAligned va (n / 2))
         faults entry)

theorem memSet2_pair_quantity_normal_or_fault_with_terminal {terminal : State → Prop} {s : State}
    {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg} (scope : InScope s va acc c) (store : StoreAcc acc)
    (gpr : acc.acctype = .AccessType_GPR) (memory : MemPremises s) (value : BitVec (n * 8))
    (width : n = 8 ∨ n = 16) (quantity : inQuantity16 va n)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (ram : ∀ alt ∈ (translate c (memOf s) (accessOf acc (isAligned va (n / 2))) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56)
    (entry : DataAbortEntryWith terminal s acc) :
    (∃ final, Mem_set__2 va n acc true false value s = .ok () final ∧ final.regs = s.regs) ∨
      ∃ final, Mem_set__2 va n acc true false value s = .error (.User (.Error_ExceptionTaken ()))
          final ∧ terminal final :=
        by
  have size : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16 := by omega
  have notFetch : (accessOf acc (isAligned va (n / 2))).fetch = false := by
      unfold accessOf; rw [gpr]; rfl
  rcases dataTranslation_cases c (memOf s) (accessOf acc (isAligned va (n / 2))) va notFetch with
    ⟨alt, pa, attrs, ng, gp, singleton, outcome⟩ | faults
  · have noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false := by
      rw [gpr]; rfl
    have chunks : ∀ selected ∈
        (translate c (memOf s) (accessOf acc (isAligned va (n / 2))) va).alts,
        ∃ pa attrs ng gp, selected.outcome = .ok pa attrs ng gp ∧
          (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 := by
      intro selected member
      rw [singleton, List.mem_singleton] at member
      subst selected
      exact ⟨pa, attrs, ng, gp, outcome, ram alt (by
          rw [singleton]; exact List.mem_singleton_self _) pa attrs ng gp outcome⟩
    cases aligned : isAligned va (n / 2)
    · obtain ⟨_, final, completed, post⟩ :=
      memSet2_unalignedPairQ_run false value scope store memory
        width aligned quantity little (by simpa only [aligned] using chunks) noHalves
      obtain ⟨_, _, _, _, _, _, _, regs, _⟩ := post
      exact Or.inl ⟨final, completed, regs⟩
    · have natural : va.toNat % (n / 2) = 0 := by unfold isAligned at aligned; simpa using aligned
      obtain ⟨_, final, completed, post⟩ := memSet2_pairQ_run false value scope store memory
        width natural quantity little (by simpa only [aligned] using chunks) noHalves
      obtain ⟨_, _, _, _, _, _, _, regs, _⟩ := post
      exact Or.inl ⟨final, completed, regs⟩
  · exact Or.inr
      (memSet2_data_quantity_fault_taken_with_terminal scope store memory (by rw [gpr]; rfl) value
          true size quantity little
      (by simpa only [ite_true, pairAlign width] using
        (translateData_fault_taken_with_terminal (n := n) scope (.inl gpr) (isAligned va (n / 2))
         faults entry)))

private theorem normalOrTakenWith_map {terminal : State → Prop} {α β : Type}
    (f : α → β) {m : SailM α} {s : State}
    {P : α → State → Prop} (read : NormalOrTakenWith terminal m s P) :
    NormalOrTakenWith terminal (f <$> m) s (fun b t => ∃ a, b = f a ∧ P a t) := by
  rcases read with ⟨a, t, completed, h⟩ | ⟨t, fault, terminalAt⟩
  · exact Or.inl ⟨f a, t, by simp only [Functor.map, EStateM.map, completed], a, rfl, h⟩
  · exact Or.inr ⟨t, by simp only [Functor.map, EStateM.map, fault], terminalAt⟩

/-- The aligned crossing pair read (two 8-aligned halves of a 16-byte or two 4-aligned halves of
an 8-byte pair), with the second half's postcondition strengthened by a free proposition `R` that
the whole read then carries (D2436: generalized in place; `R := True` is the original statement).
With `R := False` it says a crossing pair read whose halves cannot both complete normally is taken.
-/
theorem read2_alignedPairCross_with_terminal_R {terminal : State → Prop} {s : State} (R : Prop)
    {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg} (scope : InScope s va acc c) (data : DataLoadAcc acc)
    (memory : MemPremises s) (width : n = 8 ∨ n = 16)
    (aligned : isAligned va (n / 2) = true) (crosses : ¬ inQuantity16 va n)
    (gpr : acc.acctype = .AccessType_GPR) (little : runVal (BigEndian acc.acctype) s = some false)
    (Stable : State → Prop)
    (first : ∀ t, Frame s t → NormalOrTakenWith terminal (AArch64_MemSingle_read va (readHalf n)
                                                          acc true) t
      (fun _ u => u.regs = s.regs ∧ Stable u))
    (second : ∀ t, t.regs = s.regs → Stable t →
      NormalOrTakenWith terminal
          (AArch64_MemSingle_read (BitVec.addInt va (readHalf n)) (readHalf n) acc true) t
        (fun _ u => u.regs = s.regs ∧ R)) :
    NormalOrTakenWith terminal (Mem_read__2 va n acc true false) s
      (fun _ t => t.regs = s.regs ∧ R) :=
      by
  have modelAligned := readAlignment (va := va) (n := n) (pair := true) (aligned := true)
    (by omega) (fun _ => width) aligned
  change IsAligned__1 va (readHalf n : Int) = true at modelAligned
  have noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false := by
    rw [gpr]; rfl
  have hbe : LdstKit.bigEnd s.regs = false := by
    rw [data.be] at little
    unfold runVal at little
    rw [LdstKit.bigEndian_run s scope.execEL0 scope.aarch64 scope.noA32 scope.aa64el0] at little
    exact Option.some.inj little
  have quantityFalse :
      (Align_bits (BitVec.subInt (BitVec.addInt va (n : Int)) 1) 16 == Align_bits va 16) = false :=
        by
    unfold inQuantity16 at crosses
    simpa using crosses
  unfold Mem_read__2
  dsimp only
  simp only [modelAligned, noHalves, Bool.false_eq_true, Bool.not_true, ite_false, ite_true,
             pure_bind]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.frameOk (FrameOk.bind (FrameOk.occ 1640) (fun label => FrameOk.undefConstraint label))
      (fun _ _ f => f))) fun _ t f1 => ?_
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.frameOk (FrameOk.bind (FrameOk.occ 1641)
      (fun label => FrameOk.map (Sail.BitVec.castWidth (m := n * 8))
        (FrameOk.undefBvAt label (Sail.Int.toNatChecked ((n : Int) * 8))))) (fun _ _ f => f))) fun _
        u f2 => ?_
  have pref := f1.trans f2
  have lseOn : HaveLSE2Ext () u = .ok true u := by
    rw [HaveLSE2Ext, feature_run, pref.1, memory.lse2]
  have short : ((n : Int) ≤b 16) = true := by rcases width with rfl | rfl <;> rfl
  have tested :
      (do if ← HaveLSE2Ext () then AllInAlignedQuantity va n 16 else pure false : SailM Bool) u =
      .ok false u := by
    rw [bind_okS lseOn]
    simp only [ite_true]
    unfold AllInAlignedQuantity
    rw [bind_okS
      (show ArmFull.assert ((n : Int) ≤b 16) _ u = .ok () u by rw [short]; rfl)]
    rw [quantityFalse]
    rfl
  try rw [bind_assoc]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (⟨false, u, tested, rfl,
      rfl⟩ : Runs (do if ← HaveLSE2Ext () then AllInAlignedQuantity va n 16 else pure false)
      u (fun b next => b = false ∧ next = u))) fun _ next testedPost => ?_
  obtain ⟨rfl, same⟩ := testedPost
  subst next
  simp only [Bool.false_eq_true, ite_false, Bool.true_and, ite_true]
  try rw [bind_assoc]
  refine normalOrTakenWith_bind
      (normalOrTakenWith_of_run (Runs.assert (s := u) (P := fun _ t => t = u)
    (by rcases width with rfl | rfl <;> rfl) rfl)) fun _ before same => ?_
  subst before
  try rw [bind_assoc]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.frameOk (FrameOk.bind (FrameOk.occ 1644)
      (fun label => FrameOk.map _ (FrameOk.undefBV label _))) (fun _ _ f => f))) fun _ v f3 => ?_
  try rw [bind_assoc]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.frameOk (FrameOk.bind (FrameOk.occ 1645)
      (fun label => FrameOk.map _ (FrameOk.undefBV label _))) (fun _ _ f => f))) fun _ begin f4 =>
      ?_
  have ready := pref.trans (f3.trans f4)
  have lrcpc : HaveLRCPC3Ext () begin = .ok (featureAt begin.regs .FEAT_LRCPC3) begin := by
    rw [HaveLRCPC3Ext, feature_run]
  have lowFirst :
      (do let _ ← HaveLRCPC3Ext (); pure false : SailM Bool) begin = .ok false begin :=
      by
    rw [bind_okS lrcpc]
    rfl
  simp only [Bool.and_false]
  try rw [bind_assoc]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (⟨false, begin, lowFirst, rfl, rfl⟩ : Runs (do let _ ← HaveLRCPC3Ext (); pure false)
      begin (fun high t => high = false ∧ t = begin))) fun _ before low => ?_
  obtain ⟨rfl, same⟩ := low
  subst before
  simp only [Bool.false_eq_true, ite_false]
  refine normalOrTakenWith_bind (P := fun _ t => t.regs = s.regs ∧ R) ?_
    fun _ after ⟨finalRegs, hR⟩ => ?_
  · refine normalOrTakenWith_bind (P := fun _ t => t.regs = s.regs ∧ R) ?_
      fun _ finish sameRegs => ?_
    · refine normalOrTakenWith_bind (normalOrTakenWith_map _ (first begin ready)) fun low midway
        lowPost => ?_
      obtain ⟨_, _, midRegs, stable⟩ := lowPost
      refine normalOrTakenWith_bind (normalOrTakenWith_map _ (second midway midRegs stable)) fun
          high finish highPost => ?_
      obtain ⟨_, _, sameRegs⟩ := highPost
      exact Or.inl ⟨(high, low), finish, rfl, sameRegs⟩
    · exact Or.inl ⟨_, _, rfl, sameRegs⟩
  rw [data.be]
  have bigEndian := LdstKit.bigEndian_run after
    (by rw [finalRegs]; exact scope.execEL0) (by rw [finalRegs]; exact scope.aarch64)
    (by rw [finalRegs]; exact scope.noA32) (by rw [finalRegs]; exact scope.aa64el0)
  have be : LdstKit.bigEnd after.regs = false := by rw [finalRegs]; exact hbe
  rw [be] at bigEndian
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (⟨false, LdstKit.BigEnd.bigEndState after, bigEndian, rfl, rfl⟩ : Runs (BigEndian
        .AccessType_GPR)
      after (fun big t => big = false ∧ t = LdstKit.BigEnd.bigEndState after))) fun big finish
          result => ?_
  obtain ⟨rfl, rfl⟩ := result
  exact Or.inl ⟨_, _, rfl, (frame_bigEndState after).1.trans finalRegs, hR⟩

private theorem read2_alignedPairCross_with_terminal {terminal : State → Prop} {s : State}
    {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg} (scope : InScope s va acc c) (data : DataLoadAcc acc)
    (memory : MemPremises s) (width : n = 8 ∨ n = 16)
    (aligned : isAligned va (n / 2) = true) (crosses : ¬ inQuantity16 va n)
    (gpr : acc.acctype = .AccessType_GPR) (little : runVal (BigEndian acc.acctype) s = some false)
    (Stable : State → Prop)
    (first : ∀ t, Frame s t → NormalOrTakenWith terminal (AArch64_MemSingle_read va (readHalf n)
                                                          acc true) t
      (fun _ u => u.regs = s.regs ∧ Stable u))
    (second : ∀ t, t.regs = s.regs → Stable t →
      NormalOrTakenWith terminal
          (AArch64_MemSingle_read (BitVec.addInt va (readHalf n)) (readHalf n) acc true) t
        (fun _ u => u.regs = s.regs)) :
    NormalOrTakenWith terminal (Mem_read__2 va n acc true false) s (fun _ t => t.regs = s.regs) :=
  (read2_alignedPairCross_with_terminal_R True scope data memory width aligned crosses gpr little
    Stable first (fun t regs stable => (second t regs stable).imp
      (fun ⟨a, u, run, post⟩ => ⟨a, u, run, post, trivial⟩) id)).imp
    (fun ⟨a, t, run, post⟩ => ⟨a, t, run, post.1⟩) id

theorem set2_alignedPairCross_with_terminal {terminal : State → Prop} {s : State}
    {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg} (scope : InScope s va acc c) (store : StoreAcc acc)
    (memory : MemPremises s) (gpr : acc.acctype = .AccessType_GPR) (v : BitVec (n * 8))
    (width : n = 8 ∨ n = 16) (aligned : isAligned va (n / 2) = true) (crosses : ¬ inQuantity16 va n)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (Stable : State → Prop)
    (first : ∀ (value : BitVec (readHalf n * 8)) t, Frame s t →
      (∀ j < readHalf n, value.extractLsb' (8 * j) 8 = v.extractLsb' (8 * j) 8) →
      NormalOrTakenWith terminal (AArch64_MemSingle_set__1 va (readHalf n) acc true false value) t
        (fun _ u => u.regs = s.regs ∧ Stable u))
    (second : ∀ (value : BitVec (readHalf n * 8)) t, t.regs = s.regs → Stable t →
      NormalOrTakenWith terminal
          (AArch64_MemSingle_set__1 (BitVec.addInt va (readHalf n)) (readHalf n) acc true false
           value) t
        (fun _ t => t.regs = s.regs)) :
    NormalOrTakenWith terminal (Mem_set__2 va n acc true false v) s (fun _ t => t.regs = s.regs) :=
      by
  have modelAligned := readAlignment (va := va) (n := n) (pair := true) (aligned := true)
    (by omega) (fun _ => width) aligned
  change IsAligned__1 va (readHalf n : Int) = true at modelAligned
  have noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false := by
    rw [gpr]; rfl
  have hbe : LdstKit.bigEnd s.regs = false := by
    rw [store.be] at little
    unfold runVal at little
    rw [LdstKit.bigEndian_run s scope.execEL0 scope.aarch64 scope.noA32 scope.aa64el0] at little
    exact Option.some.inj little
  unfold Mem_set__2
  dsimp only
  simp only [Bool.false_eq_true, ite_false, noHalves, modelAligned, Bool.not_true, ite_true,
             pure_bind]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.frameOk (FrameOk.bind (FrameOk.occ 1646) (fun label => FrameOk.undefConstraint label))
      (fun _ _ frame => frame))) fun _ t frame => ?_
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.frameOk (FrameOk.bind (FrameOk.occ 1647) (fun label => FrameOk.undefBool label))
      (fun _ _ draw => draw))) fun _ u draw => ?_
  have checked := frame.trans draw
  rw [store.be]
  have endian := LdstKit.bigEndian_run u
    (by rw [checked.1]; exact scope.execEL0) (by rw [checked.1]; exact scope.aarch64)
    (by rw [checked.1]; exact scope.noA32) (by rw [checked.1]; exact scope.aa64el0)
  have littleAt : LdstKit.bigEnd u.regs = false := by rw [checked.1]; exact hbe
  rw [littleAt] at endian
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (⟨false, LdstKit.BigEnd.bigEndState u, endian, rfl, rfl⟩ :
      Runs (BigEndian .AccessType_GPR) u (fun big t => big = false ∧ t = LdstKit.BigEnd.bigEndState
          u)))
    fun _ endianState endianPost => ?_
  obtain ⟨rfl, rfl⟩ := endianPost
  simp only [Bool.false_eq_true, ite_false, pure_bind]
  let atStore := LdstKit.BigEnd.bigEndState u
  have total := checked.trans (frame_bigEndState u)
  have lseOn : HaveLSE2Ext () atStore = .ok true atStore := by
    rw [HaveLSE2Ext, feature_run, total.1, memory.lse2]
  have n16 : ((n : Int) ≤b 16) = true := by
    rcases width with rfl | rfl <;> rfl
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
  simp only [Bool.false_eq_true, ite_false, Bool.and_false, Bool.true_and, ite_true]
  have halfPositive : (readHalf n >b 0) = true := by rcases width with rfl | rfl <;> rfl
  try rw [bind_assoc]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run (Runs.assert (s := atStore)
    (P := fun _ t => t = atStore) halfPositive rfl)) fun _ state same => ?_
  subst state
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.frameOk (FrameOk.occ 1650) (fun _ _ f => f))) fun label w f1 => ?_
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.frameOk (FrameOk.map _ (FrameOk.undefBV label _)) (fun _ _ f => f))) fun _ v1 f2 => ?_
  try rw [bind_assoc]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.frameOk (FrameOk.occ 1651) (fun _ _ f => f))) fun label v2 f3 => ?_
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.frameOk (FrameOk.map _ (FrameOk.undefBV label _)) (fun _ _ f => f))) fun _ ready f4 => ?_
  have readyFrame := ((total.trans f1).trans f2).trans (f3.trans f4)
  have fullWidth : (((n : Int) *i 8) == (((readHalf n : Int) *i 8) +i ((readHalf n : Int) *i 8))) =
      true :=
    by
    rcases width with rfl | rfl <;> rfl
  try rw [bind_assoc]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run (Runs.assert (s := ready)
    (P := fun _ t => t = ready) fullWidth rfl)) fun _ state same => ?_
  subst state
  have lrcpc : HaveLRCPC3Ext () ready = .ok (featureAt ready.regs .FEAT_LRCPC3) ready := by
    rw [HaveLRCPC3Ext, feature_run]
  try rw [bind_assoc]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.ofOk (P := fun b t => b = featureAt ready.regs .FEAT_LRCPC3 ∧ t = ready) lrcpc
     ⟨rfl, rfl⟩))
    fun _ before low => ?_
  obtain ⟨rfl, same⟩ := low
  subst before
  simp only [Bool.false_eq_true, ite_false, pure_bind]
  have halfWidth :
      (readHalf n == 1 || readHalf n == 2 || readHalf n == 4 || readHalf n == 8 || readHalf n == 16)
          = true :=
    by
    rcases width with rfl | rfl <;> rfl
  try rw [bind_assoc]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run (Runs.assert (s := ready)
    (P := fun _ t => t = ready) halfWidth rfl)) fun _ state same => ?_
  subst state
  try rw [bind_assoc]
  refine normalOrTakenWith_bind (first _ ready readyFrame ?_) fun _ middle firstPost => ?_
  case refine_2 => exact second _ middle firstPost.1 firstPost.2
  · intro j hj
    have ediv2 (x : Int) : x.ediv 2 = x / 2 := rfl
    rw [extractLsb'_castWidth _, extractLsb'_castWidth _, byte_extract]
    · congr 1
      simp (disch := omega) only [Int.toNatChecked_of_nonneg, ediv2]; omega
    all_goals simp (disch := omega) only [readHalf, Int.toNatChecked_of_nonneg, ediv2] at hj ⊢ <;>
      omega


theorem memRead2_pairAlignedCross_normal_or_fault_with_terminal {terminal : State → Prop}
    {s : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg} (scope : InScope s va acc c) (data : DataLoadAcc acc)
    (memory : MemPremises s) (width : n = 8 ∨ n = 16)
    (aligned : isAligned va (n / 2) = true) (crosses : ¬ inQuantity16 va n)
    (gpr : acc.acctype = .AccessType_GPR)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (firstBacking : ∀ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < readHalf n, isMMIO (pa + i) = false) ∧ pa + readHalf n ≤ 2 ^ 56 ∧
          ReadBacked (readHalf n) pa {s with mem := applyUpdate c.ee s.mem alt.update})
    (secondBacking : ∀ low t,
      ReadPost s (translate c (memOf s) (accessOf acc true) va) c.ee (readHalf n) low t →
      InScope t (BitVec.addInt va (readHalf n)) acc c ∧
        ∀ alt ∈ (translate c (memOf t) (accessOf acc true) (BitVec.addInt va (readHalf n))).alts,
          ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
            (∀ i < readHalf n, isMMIO (pa + i) = false) ∧ pa + readHalf n ≤ 2 ^ 56 ∧
              ReadBacked (readHalf n) pa {t with mem := applyUpdate c.ee t.mem alt.update})
    (entry : ∀ t, t.regs = s.regs → DataAbortEntryWith terminal t acc) :
    (∃ value final, Mem_read__2 va n acc true false s = .ok value final ∧ final.regs = s.regs) ∨
      ∃ final, Mem_read__2 va n acc true false s = .error (.User (.Error_ExceptionTaken ())) final ∧
          terminal final :=
        by
  have halfWidth : readHalf n = 1 ∨ readHalf n = 2 ∨ readHalf n = 4 ∨ readHalf n = 8 ∨ readHalf n =
      16 :=
    by
    rw [readHalf_eq]; omega
  have halfAligned : isAligned va (readHalf n) = true := by rwa [readHalf_eq]
  have firstQuantity := inQuantity16_of_aligned halfWidth halfAligned
  have secondQuantity := readSecond_quantity (va := va) width aligned
  have premises {t : State} (regs : t.regs = s.regs) : MemPremises t :=
    ⟨regs ▸ memory.lse2, regs ▸ memory.noMTE2,
      (runVal_regs (alignmentEnforced_det s scope.execEL0) regs).trans memory.noAlignCheck⟩
  have raw := read2_alignedPairCross_with_terminal (terminal := terminal) scope data memory width
      aligned crosses gpr little
    (fun t => ∃ low, ReadPost s (translate c (memOf s) (accessOf acc true) va) c.ee (readHalf n)
     low t) ?_ ?_
  case refine_1 =>
    intro t frame
    have translated := inScope_same_regs_mem scope frame.1 frame.2.1
    have sameMem : memOf t = memOf s := by unfold memOf; rw [frame.2.1]
    have runHalf := memSingleRead_dataChunk_normal_or_fault_with_terminal translated halfWidth data
        true firstQuantity
      (premises frame.1) (fun _ => rfl)
      (by rw [sameMem]; intro alt member pa attrs ng gp outcome
          obtain ⟨ordinary, wrap, bytes⟩ := firstBacking alt member pa attrs ng gp outcome
          refine ⟨ordinary, wrap, ?_⟩
          unfold ReadBacked at bytes ⊢
          simpa only [frame.2.1] using bytes)
      (entry t frame.1)
    unfold AArch64_MemSingle_read
    dsimp only
    rcases runHalf with ⟨val, u, completed, post⟩ | fault
    · rw [sameMem] at post
      have same : u.regs = t.regs := by
        obtain ⟨_, _, _, _, _, _, _, regs, _⟩ := post
        exact regs
      exact Or.inl ⟨val, u, completed, same.trans frame.1, val, ReadPost.before frame post⟩
    · exact Or.inr fault
  case refine_2 =>
    intro t regs post
    obtain ⟨low, post⟩ := post
    obtain ⟨here, backing⟩ := secondBacking low t post
    have runHalf := memSingleRead_dataChunk_normal_or_fault_with_terminal here halfWidth data true
        secondQuantity
      (premises regs) (fun _ => rfl) backing (entry t regs)
    unfold AArch64_MemSingle_read
    dsimp only
    rcases runHalf with ⟨val, u, completed, post⟩ | fault
    · obtain ⟨_, _, _, _, _, _, _, same, _⟩ := post
      exact Or.inl ⟨val, u, completed, same.trans regs⟩
    · exact Or.inr fault
  rcases raw with ⟨val, final, completed, regs⟩ | fault
  · exact Or.inl ⟨val, final, completed, regs⟩
  · exact Or.inr fault

private theorem storeHalf_with_terminal {terminal : State → Prop} {s : State} {va : BitVec 64}
    {acc : AccessDescriptor} {c : Cfg} {n : Nat}
    (scope : InScope s va acc c) (store : StoreAcc acc) (gpr : acc.acctype = .AccessType_GPR)
    (value : BitVec (n * 8)) (memory : MemPremises s)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (quantity : inQuantity16 va n)
    (ram : ∀ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56)
    (entry : DataAbortEntryWith terminal s acc) :
    NormalOrTakenWith terminal (AArch64_MemSingle_set__1 va n acc true false value) s
      (fun _ t => StorePost s (translate c (memOf s) (accessOf acc true) va) c.ee n
        (Sail.BitVec.castWidth value) t) := by
  have data : (accessOf acc true).fetch = false := by unfold accessOf; rw [gpr]; rfl
  rcases dataTranslation_cases c (memOf s) (accessOf acc true) va data with
    ⟨alt, pa, attrs, ng, gp, singleton, outcome⟩ | faults
  · have chunks : ∀ selected ∈ (translate c (memOf s) (accessOf acc true) va).alts,
        ∃ pa attrs ng gp, selected.outcome = .ok pa attrs ng gp ∧
          (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 := by
      intro selected member
      rw [singleton, List.mem_singleton] at member
      subst selected
      exact ⟨pa, attrs, ng, gp, outcome, ram alt (by
          rw [singleton]; exact List.mem_singleton_self _) pa attrs ng gp outcome⟩
    obtain ⟨v, t, actual, post⟩ := storeSingle_run true value scope store memory.lse2 memory.noMTE2
      width quantity chunks
    exact Or.inl ⟨v, t, actual, by simpa only [castWidth_eq_cast (Nat.mul_comm _ _)] using post⟩
  · exact Or.inr
      (memSingleSet_fault_taken_with_terminal terminal s va n acc true false value width quantity
          memory.lse2 memory.noMTE2
      (translateData_fault_taken_with_terminal scope (.inl gpr) true faults entry))

theorem memSet2_pairAlignedCross_normal_or_fault_with_terminal {terminal : State → Prop} {s : State}
    {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg} (scope : InScope s va acc c) (store : StoreAcc acc)
    (memory : MemPremises s) (gpr : acc.acctype = .AccessType_GPR) (value : BitVec (n * 8))
    (width : n = 8 ∨ n = 16) (aligned : isAligned va (n / 2) = true) (crosses : ¬ inQuantity16 va n)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (firstRam : ∀ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < readHalf n, isMMIO (pa + i) = false) ∧ pa + readHalf n ≤ 2 ^ 56)
    (secondRam : ∀ low t,
      StorePost s (translate c (memOf s) (accessOf acc true) va) c.ee (readHalf n) low t →
      InScope t (BitVec.addInt va (readHalf n)) acc c ∧
        ∀ alt ∈ (translate c (memOf t) (accessOf acc true) (BitVec.addInt va (readHalf n))).alts,
          ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
            (∀ i < readHalf n, isMMIO (pa + i) = false) ∧ pa + readHalf n ≤ 2 ^ 56)
    (entry : ∀ t, t.regs = s.regs → DataAbortEntryWith terminal t acc) :
    (∃ final, Mem_set__2 va n acc true false value s = .ok () final ∧ final.regs = s.regs) ∨
      ∃ final, Mem_set__2 va n acc true false value s = .error (.User (.Error_ExceptionTaken ()))
          final ∧ terminal final :=
        by
  have halfWidth : readHalf n = 1 ∨ readHalf n = 2 ∨ readHalf n = 4 ∨ readHalf n = 8 ∨ readHalf n =
      16 :=
    by
    rw [readHalf_eq]; omega
  have halfAligned : isAligned va (readHalf n) = true := by rwa [readHalf_eq]
  have firstQuantity := inQuantity16_of_aligned halfWidth halfAligned
  have secondQuantity := readSecond_quantity (va := va) width aligned
  have premises {t : State} (regs : t.regs = s.regs) : MemPremises t :=
    ⟨regs ▸ memory.lse2, regs ▸ memory.noMTE2,
      (runVal_regs (alignmentEnforced_det s scope.execEL0) regs).trans memory.noAlignCheck⟩
  have raw := set2_alignedPairCross_with_terminal (terminal := terminal) scope store memory gpr
      value width aligned crosses little
    (fun t => ∃ low, StorePost s (translate c (memOf s) (accessOf acc true) va) c.ee (readHalf n)
     low t) ?_ ?_
  case refine_1 =>
    intro low t frame _
    have here := inScope_same_regs_mem scope frame.1 frame.2.1
    have sameMem : memOf t = memOf s := by unfold memOf; rw [frame.2.1]
    rcases storeHalf_with_terminal here store gpr low (premises frame.1) halfWidth firstQuantity
      (by rw [sameMem]; exact firstRam) (entry t frame.1) with ⟨u, after, completed, post⟩ | fault
    · rw [sameMem] at post
      have same : after.regs = t.regs := by
        obtain ⟨_, _, _, _, _, _, _, regs, _⟩ := post
        exact regs
      exact Or.inl ⟨u, after, completed, same.trans frame.1, _, StorePost.before frame post⟩
    · exact Or.inr fault
  case refine_2 =>
    intro high t regs ⟨low, post⟩
    obtain ⟨here, ram⟩ := secondRam low t post
    rcases storeHalf_with_terminal here store gpr high (premises regs) halfWidth secondQuantity
      ram (entry t regs) with ⟨u, after, completed, post⟩ | fault
    · obtain ⟨_, _, _, _, _, _, _, same, _⟩ := post
      exact Or.inl ⟨u, after, completed, same.trans regs⟩
    · exact Or.inr fault
  rcases raw with ⟨u, final, completed, regs⟩ | fault
  · cases u
    exact Or.inl ⟨final, completed, regs⟩
  · exact Or.inr fault

end IsaWitness.Std.Translate.Proof
end
