/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.StoreData
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StoreCross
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
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreCross
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreLocal
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreProof
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreStmt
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
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LoadCross

import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LoadCross
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LoadData
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem.Store IsaWitness.Std.Regime IsaWitness.Std.Translate
namespace IsaWitness.Std.Translate.Proof
set_option autoImplicit false
open IsaWitness.Std.Translate.Proof.StepInt

private theorem storeChunk_normal_or_fault {t : State} {va : BitVec 64} {acc : AccessDescriptor}
    {c : Cfg}
    (scope : InScope t va acc c) (store : StoreAcc acc)
    (aligned : Bool) (value : BitVec 8)
    (lse : featureAt t.regs .FEAT_LSE2 = true) (mte : featureAt t.regs .FEAT_MTE2 = false)
    (ram : ∀ alt ∈ (translate c (memOf t) (accessOf acc aligned) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp → isMMIO pa = false ∧ pa + 1 ≤ 2 ^ 56)
    (entry : DataAbortEntry t acc) :
    NormalOrTaken (AArch64_MemSingle_set va 1 acc aligned value) t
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
    exact normalOrTaken_of_run (by simpa only [Sail.BitVec.castWidth_eq] using (
      storeSingle_run aligned value scope store lse mte (.inl rfl) quantity chunks))
  · exact Or.inr (memSingleSet_fault_taken t va 1 acc aligned false value (.inl rfl) quantity
      lse mte (translateData_fault_taken scope store.gpr aligned faults entry))

/-- A successful store chunk keeps a later walk in scope when the payload is disjoint
from the descriptors read by that walk. -/
theorem storeDataPost_scopeFrame {s t : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    {n : Nat}
    (dataKind : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD) (aligned : Bool)
        (value : BitVec (8 * n))
    (post : StorePost s (translate c (memOf s) (accessOf acc aligned) va) c.ee n value t)
    (x : BitVec 64) (access : Access)
    (noAlias : ∀ alt ∈ (translate c (memOf s) (accessOf acc aligned) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
      ∀ a ∈ (translate c (memOf s) access x).reads, ∀ i < n, ∀ j < 8, pa + i ≠ a + j) :
    t.regs = s.regs ∧
      (translate c (memOf t) access x).reads = (translate c (memOf s) access x).reads ∧
      ∀ address : Nat, (s.mem[address]?).isSome → (t.mem[address]?).isSome := by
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
  let afterLeaf := {s with mem := applyUpdate c.ee s.mem alt.update}
  have sameReads : (translate c (memOf afterLeaf) access x).reads =
      (translate c (memOf s) access x).reads :=
    by
    cases upd : alt.update with
    | none =>
      have sameMem : memOf afterLeaf = memOf s := by simp only [afterLeaf, upd, applyUpdate]
      rw [sameMem]
    | some update =>
      have choose : okResult (translate c (memOf s) (accessOf acc aligned) va) = some
          (pa, some update) :=
        by
        rw [okResult, singleton]
        cases alt with
        | mk out u =>
          change out = .ok pa attrs ng gp at outcome
          change u = some update at upd
          rw [outcome, upd]
      have valid : ValidUpdates (memOf s) c [update] := by
        constructor
        · intro u inside
          rw [List.mem_singleton] at inside
          subst u
          exact valid_of_okResult c (memOf s) (accessOf acc aligned) va choose
        · intro left inLeft right inRight _
          rw [List.mem_singleton] at inLeft inRight
          rw [inLeft, inRight]
      have relate : memOf afterLeaf = applyUs c.ee (memOf s) [update] := by
        change (fun a => (applyUpdate c.ee s.mem alt.update).getD a 0#8) = _
        rw [upd]
        exact memOf_applyUpdate c.ee s.mem update
      rw [relate]
      exact (translate_after_updates c (memOf s) [update] valid access x).1
  refine ⟨regs, ?_, ?_⟩
  · have eq : translate c (memOf t) access x = translate c (memOf afterLeaf) access x := by
      apply readSetLocal
      intro address found j index
      rw [sameReads] at found
      have disjoint := fun i hi => noAlias alt member pa attrs ng gp outcome address found i hi j
          index
      have byte := storeBytes_getElem?_out afterLeaf.mem pa value (address + j) disjoint
      simp only [memOf, mem, Std.ExtHashMap.getD_eq_getD_getElem?]
      exact congrArg (fun result : Option (BitVec 8) => result.getD 0) byte.symm
    rw [eq, sameReads]
  · intro address present
    have leafPresent : (afterLeaf.mem[address]?).isSome :=
      applyUpdate_isSome c.ee s.mem alt.update address present
    have survives (indices : List Nat) (m : Std.ExtHashMap Nat (BitVec 8))
        (h : (m[address]?).isSome) :
        ((indices.foldl (fun m i => m.insert (pa + i) (value.extractLsb' (8 * i) 8))
            m)[address]?).isSome :=
          by
      induction indices generalizing m with
      | nil => exact h
      | cons i rest ih =>
        simp only [List.foldl_cons]
        apply ih
        rw [Std.ExtHashMap.getElem?_insert]
        split
        · rfl
        · exact h
    rw [mem, storeBytes_eq_range]
    exact survives _ afterLeaf.mem leafPresent

private theorem storePost_scopeFrame {s t : State} {va : BitVec 64} {acc : AccessDescriptor}
    {c : Cfg} {n : Nat}
    (gpr : acc.acctype = .AccessType_GPR) (aligned : Bool) (value : BitVec (8 * n))
    (post : StorePost s (translate c (memOf s) (accessOf acc aligned) va) c.ee n value t)
    (x : BitVec 64) (access : Access)
    (noAlias : ∀ alt ∈ (translate c (memOf s) (accessOf acc aligned) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
      ∀ a ∈ (translate c (memOf s) access x).reads, ∀ i < n, ∀ j < 8, pa + i ≠ a + j) :
    t.regs = s.regs ∧
      (translate c (memOf t) access x).reads = (translate c (memOf s) access x).reads ∧
      ∀ address : Nat, (s.mem[address]?).isSome → (t.mem[address]?).isSome :=
  storeDataPost_scopeFrame (.inl gpr) aligned value post x access noAlias

theorem memSet2_byteCross_of_guard {s : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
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
      NormalOrTaken (AArch64_MemSingle_set (va + BitVec.ofNat 64 i) 1 acc aligned value) t
        (fun _ u => u.regs = s.regs ∧ Stable u.mem)) :
    NormalOrTaken (Mem_set__2 va n acc pair false v) s (fun _ t => t.regs = s.regs ∧ Stable
                                                        t.mem) :=
      by
  have hbe : LdstKit.bigEnd s.regs = false := by
    rw [dataEndian] at little
    unfold runVal at little
    rw [LdstKit.bigEndian_run s scope.execEL0 scope.aarch64 scope.noA32 scope.aa64el0] at little
    exact Option.some.inj little
  unfold Mem_set__2
  dsimp only
  simp only [Bool.false_eq_true, ite_false, noHalves, Bool.false_and, unaligned, Bool.not_false,
             ite_true]
  refine normalOrTaken_bind (normalOrTaken_of_run
    (Runs.frameOk (FrameOk.bind (FrameOk.occ 1646) (fun label => FrameOk.undefConstraint label))
      (fun _ _ frame => frame))) fun _ t frame => ?_
  refine normalOrTaken_bind (normalOrTaken_of_run
    (Runs.frameOk (FrameOk.bind (FrameOk.occ 1647) (fun label => FrameOk.undefBool label))
      (fun _ _ draw => draw))) fun _ u draw => ?_
  have init := frame.trans draw
  refine normalOrTaken_bind (normalOrTaken_of_run (guard u init))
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
  refine normalOrTaken_bind (normalOrTaken_of_run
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
  refine normalOrTaken_bind (normalOrTaken_of_run
    (⟨false, atStore, query, rfl,
      rfl⟩ : Runs (do if ← HaveLSE2Ext () then AllInAlignedQuantity va n 16 else pure false)
      atStore (fun quantity state => quantity = false ∧ state = atStore))) fun _ state tested => ?_
  obtain ⟨rfl, rfl⟩ := tested
  simp only [Bool.false_eq_true, ite_false, Bool.and_false]
  have sizeOk : ArmFull.assert (n >b 1) "sail-inputs/03-v8_base.sail:28314.23-28314.24" atStore =
      .ok () atStore := by rcases width with rfl | rfl | rfl | rfl <;> rfl
  try rw [bind_assoc]
  refine normalOrTaken_bind
      (normalOrTaken_of_run (Runs.ofOk (P := fun _ t => t = atStore) sizeOk rfl)) fun _ state
          same => ?_
  subst state
  refine normalOrTaken_bind (normalOrTaken_of_run
    (Runs.frameOk (FrameOk.occ 1648) (fun _ _ f => f))) fun label w f1 => ?_
  refine normalOrTaken_bind (normalOrTaken_of_run
    (Runs.frameOk (FrameOk.map _ (FrameOk.undefBV label _)) (fun _ _ f => f))) fun _ v1 f2 => ?_
  try rw [bind_assoc]
  refine normalOrTaken_bind (normalOrTaken_of_run
    (Runs.frameOk (FrameOk.occ 1649) (fun _ _ f => f))) fun label v2 f3 => ?_
  refine normalOrTaken_bind (normalOrTaken_of_run
    (Runs.frameOk (FrameOk.map _ (FrameOk.undefBV label _)) (fun _ _ f => f))) fun _ ready f4 => ?_
  have readyFrame := ((total.trans f1).trans f2).trans (f3.trans f4)
  have lrcpc : HaveLRCPC3Ext () ready = .ok (featureAt ready.regs .FEAT_LRCPC3) ready := by
    rw [HaveLRCPC3Ext, feature_run]
  have highFirst : (do let _ ← HaveLRCPC3Ext (); pure false : SailM Bool) ready = .ok false ready :=
      by
    rw [bind_okS lrcpc]
    rfl
  refine normalOrTaken_bind (normalOrTaken_of_run
    (⟨false, ready, highFirst, rfl, rfl⟩ : Runs
      (do let _ ← HaveLRCPC3Ext (); pure false) ready
      (fun high state => high = false ∧ state = ready))) fun _ state determined => ?_
  obtain ⟨rfl, same⟩ := determined
  subst state
  simp only [Bool.false_eq_true, ite_false]
  have first := lane 0 (by omega) false (Sail.BitVec.extractLsb v 7 0) ready readyFrame.1
    (by rw [readyFrame.2.1]; exact initial)
  simp only [BitVec.add_zero] at first
  try rw [bind_assoc]
  refine normalOrTaken_bind first fun _ u memoryPost => ?_
  obtain ⟨regs, stable⟩ := memoryPost
  obtain ⟨draw, devPage⟩ := devpage2_run u
  try rw [bind_assoc]
  refine normalOrTaken_bind (normalOrTaken_of_run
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
  refine normalOrTaken_bind
      (normalOrTaken_of_run (Runs.ofOk (P := fun _ t => t = bumpState 1195 u) allowed rfl)) fun _
          state same => ?_
  subst state
  try rw [bind_assoc]
  refine normalOrTaken_bind
    (normalOrTaken_forIn 1 (n - 1) _ (fun _ (_ : Unit) t => t.regs = s.regs ∧ Stable t.mem)
      ?_ () (bumpState 1195 u) ⟨regs, stable⟩ ?_) fun _ final after => ?_
  · intro i lower upper _ state post
    simp only [addInt_natCast]
    try rw [bind_assoc]
    refine normalOrTaken_bind (lane i (by omega) _ _ state post.1 post.2) fun _ endState effect =>
        ?_
    exact Or.inl ⟨_, _, rfl, (), rfl, effect⟩
  · simp [RangeFold.boundsFrom]
    omega
  · exact Or.inl ⟨(), final, rfl, after⟩


/-- A crossing store checks each actual byte, keeping every later walk in scope.
The payload of each successful byte is disjoint from the walked descriptors. -/
theorem memSet2_dataByteCross_normal_or_fault_regs {s : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor}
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
    (entry : ∀ t, t.regs = s.regs → DataAbortEntry t acc) :
    (∃ final, Mem_set__2 va n acc pair false value s = .ok () final ∧ final.regs = s.regs) ∨
      ∃ final, Mem_set__2 va n acc pair false value s = .error (.User (.Error_ExceptionTaken ()))
          final :=
        by
  have raw := memSet2_byteCross_of_guard scope store.be memory
    (fun t frame => unalignedFaults_run scope store memory frame.1) noHalves value width
    pair misaligned crosses little
    (CrossingReadMemory s c acc va n) ⟨fun _ _ => rfl, fun _ => id⟩ ?_
  case refine_1 =>
    intro i hi flag byte t regs stable
    have here := inScope_transport (scopes i hi) regs (stable.1 i hi) stable.2
    have result := storeChunk_normal_or_fault here store flag byte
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

theorem memSet2_dataByteCross_normal_or_fault {s : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor}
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
    (entry : ∀ t, t.regs = s.regs → DataAbortEntry t acc) :
    (∃ final, Mem_set__2 va n acc pair false value s = .ok () final) ∨
      ∃ final, Mem_set__2 va n acc pair false value s = .error (.User (.Error_ExceptionTaken ()))
          final :=
        by
  rcases memSet2_dataByteCross_normal_or_fault_regs scope scopes store memory noHalves value width
      pair misaligned crosses little ram entry with ⟨final, completed, _⟩ | fault
  · exact Or.inl ⟨final, completed⟩
  · exact Or.inr fault

theorem memSet2_gprByteCross_normal_or_fault {s : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor}
    {c : Cfg} (scope : InScope s va acc c)
        (scopes : ∀ i < n, InScope s (va + BitVec.ofNat 64 i) acc c)
    (store : StoreAcc acc) (memory : MemPremises s) (gpr : acc.acctype = .AccessType_GPR)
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
    (entry : ∀ t, t.regs = s.regs → DataAbortEntry t acc) :
    (∃ final, Mem_set__2 va n acc pair false value s = .ok () final) ∨
      ∃ final, Mem_set__2 va n acc pair false value s = .error (.User (.Error_ExceptionTaken ()))
          final :=
  memSet2_dataByteCross_normal_or_fault scope scopes store memory (by rw [gpr]; rfl)
    value width pair misaligned crosses little ram entry

theorem memSet2_cross_normal_or_fault {s : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor}
    {c : Cfg} (scope : InScope s va acc c)
        (scopes : ∀ i < n, InScope s (va + BitVec.ofNat 64 i) acc c)
    (store : StoreAcc acc) (memory : MemPremises s) (gpr : acc.acctype = .AccessType_GPR)
    (value : BitVec (n * 8)) (width : n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (crosses : ¬ inQuantity16 va n) (little : runVal (BigEndian acc.acctype) s = some false)
    (ram : ∀ i < n, ∀ aligned (t : State), t.regs = s.regs → CrossingReadMemory s c acc va n t.mem →
      ∀ alt ∈ (translate c (memOf t) (accessOf acc aligned) (va + BitVec.ofNat 64 i)).alts,
        ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
          isMMIO pa = false ∧ pa + 1 ≤ 2 ^ 56 ∧
          ∀ j < n, ∀ a ∈ (translate c (memOf s) (accessOf acc true) (va + BitVec.ofNat 64 j)).reads,
            ∀ k < 8, pa ≠ a + k)
    (entry : ∀ t, t.regs = s.regs → DataAbortEntry t acc) :
    (∃ final, Mem_set__2 va n acc false false value s = .ok () final) ∨
      ∃ final, Mem_set__2 va n acc false false value s = .error (.User (.Error_ExceptionTaken ()))
          final :=
        by
  have size : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16 := .inr width
  have aligned : isAligned va n = false := by
    cases test : isAligned va n
    · rfl
    · exact False.elim (crosses (inQuantity16_of_aligned size test))
  exact memSet2_gprByteCross_normal_or_fault scope scopes store memory gpr value width
    false (isAligned1_false va n size aligned) crosses little ram entry


end IsaWitness.Std.Translate.Proof

end
