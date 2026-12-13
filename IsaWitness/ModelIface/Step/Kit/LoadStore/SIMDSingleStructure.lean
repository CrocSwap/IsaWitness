/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDSingleStructure.Defs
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
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.FeatureGate.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.FeatureProgram
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.FeatureProgram.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Align
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Align.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.PairFrames
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.RangeTransfer
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.RangeTransfer.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.SIMDFP
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDFP
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDFP.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDFPEffects.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDFPPair.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDFPPairEffects.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.SIMDFPPairFrames
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDFPPairLoad.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDFPPairStore.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.SIMDStructure
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDStructure.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDStructureAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.SIMDStructureLane
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDStructureLane
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDStructureLoop.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDStructureModel
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Sequence
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Sequence
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDesc
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescASIMD
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.GcsPush
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MemStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MpamASIMD
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MpamEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Security
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescASIMD
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescEL0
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
public import IsaWitness.ModelIface.Core.Tools.Pilot.PureInterface
public import IsaWitness.ModelIface.Core.Tools.Pilot.StepCert
public import IsaWitness.ModelIface.Core.Tools.Pilot.StepRuntime
public import IsaWitness.ModelIface.Core.Tools.Pilot.StructuredFacts
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.RangeFold
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.RangeFold.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.ReadyBtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.ReadyBtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.ScalarFP.EffectBounds
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.ScalarFP.EffectBounds.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdLength
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdLength
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdLengthQuery
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdLengthQuery.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdReg
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdReg
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdReg.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdVectorStore
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdVectorStore.Defs
public import IsaWitness.ModelIface.Core.Tools.NoReturn
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrameLeaves
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorEnable
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorEnable.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorEnableModel
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorEnableModel.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorResult
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorResult.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

/-! Exact single-register ASIMD structure transfers. Generated by tools/gen_simd_single_structure.py. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem IsaWitness.Std.MemStep IsaWitness.Std.SimdAccess
    IsaWitness.Std.Regime
open IsaWitness.Std.Forms.ScalarFP (ProgramEffects)
open IsaWitness.Std.UserView
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.Std.LdstKit

private theorem oneIteration {α : Type} (f : Int → α → SailM (ForInStep α)) (a : α) :
    (forIn (m := SailM) (RangeFold.bounds 1) a f) =
      (do
        let action ← f 0 a
        match action with | .yield v => pure v | .done v => pure v : SailM α) := by
  funext state
  change IntRange.forIn'.loop (RangeFold.bounds 1) (fun i _ b => f i b) a 0 (by decide) state = _
  have start : (0 : Int) ∈ RangeFold.bounds 1 := by rw [RangeFold.mem_bounds]; decide
  rw [IntRange.forIn'.loop.eq_1, dite_eq_left start]
  simp only [bind, EStateM.bind]
  cases h : f 0 a state with
  | error err t => rfl
  | ok action t =>
    cases action
    · rfl
    · rename_i v
      have after (h : (1 - (RangeFold.bounds 1).start) % (RangeFold.bounds 1).step = 0) :
          IntRange.forIn'.loop (RangeFold.bounds 1) (fun i _ b => f i b) v 1 h t = .ok v t := by
        have outside : (1 : Int) ∉ RangeFold.bounds 1 := by rw [RangeFold.mem_bounds]; decide
        rw [IntRange.forIn'.loop.eq_1, dite_eq_right outside]
        rfl
      exact after _

private theorem readReplicate_run (sz : StructureSize) (rt : Fin 32) (addr : BitVec 64)
    (acc : AccessDescriptor) (m : SailM Unit) (k : Prog) (s : State)
        (hs : ReadyBtiStep.ExecutionConfig s.regs)
    (next : ∀ t, ReadyBtiStep.ExecutionConfig t.regs → m t = k.run t) :
    EStateM.bind (replicateModel sz rt addr acc) (fun _ => m) s =
        (replicateProg sz rt addr acc k).run s :=
      by
  simp only [replicateModel, replicateProg, Prog.run_call, Call.run, Mem.Call.run,
             Prog.thenProg_run,
    bind, EStateM.bind]
  cases h : Mem_read addr sz.lane.bytes acc s with
  | error err t => simp only [h]
  | ok lane t =>
    have ht := read_ok_execConfig (.mem (.read addr sz.lane.bytes acc)) (Or.inl rfl) s lane t h hs
    simp only [h]
    rw [← SimdReg.writeV_run rt sz.valid (fun _ => repeatedLane sz lane) t ht]
    cases used : V_set rt.val sz.bits (repeatedLane sz lane) t with
    | error err out => simp only [used, bind, EStateM.bind]
    | ok _ out =>
      have ho := vectorSet_ok_execConfig rt.val sz.bits (repeatedLane sz lane) t out used ht
      simpa only [used, bind, EStateM.bind] using next out ho

private theorem storeStructureLane_runWith (sz : StructureSize) (e : Nat) (he : e < sz.elements)
    (rt : Fin 32) (addr : BitVec 64) (acc : AccessDescriptor) (m : SailM Unit) (k : Prog)
    (s : State) (next : ∀ v t, Mem_set addr sz.lane.bytes acc v s = .ok () t → m t = k.run t) :
    EStateM.bind (storeStructureLaneModel sz e rt.val addr acc) (fun _ => m) s =
      (storeStructureLane sz e rt addr acc k).run s := by
  simp only [storeStructureLaneModel, storeStructureLane, Prog.run_peek, Prog.run_call, Call.run,
             Mem.Call.run,
    Bind.bind, EStateM.bind, SimdReg.readV_run rt sz.bits sz.valid, structureElemRead_model sz e he,
    Pure.pure, EStateM.pure]
  cases saved : Mem_set addr sz.lane.bytes acc
      (structureElemRead sz e (SimdReg.readV rt sz.bits s.regs)) s with
  | error err t => simp only [saved]
  | ok v t =>
    cases v
    simpa only [saved] using next _ t saved

private theorem rawLane_eq (sz : StructureSize) (load : Bool) (index : Int) (rt : Fin 32)
    (addr : BitVec 64)
    (acc : AccessDescriptor) (seed : BitVec 128) (element : BitVec sz.lane.bits) :
    rawSingleTransfer sz.bits sz.lane.bits index (structureOp load) false addr acc rt.val seed
        element =
      (do let _ ← laneTransferModel sz load index rt addr acc
          pure (BitVec.ofNat 64 sz.lane.bytes) : SailM (BitVec 64)) := by
  obtain ⟨q, lane⟩ := sz
  cases lane <;> cases load <;>
    simp only [rawSingleTransfer, laneTransferModel, loadStructureLaneModel,
               storeStructureLaneModel,
      StructureSize.bits, StructureLaneSize.bits, StructureLaneSize.bytes, Nat.reduceMul,
          structureOp,
      show (MemOp.MemOp_LOAD == .MemOp_LOAD) = true by decide,
      show (MemOp.MemOp_STORE == .MemOp_LOAD) = false by decide, Bool.false_eq_true, Bool.true_eq,
          ↓reduceIte,
      show (Sail.Int.toNatChecked ((1 : Int) - 1)) = 0 by rfl,
      show (0 : Nat) = 0 from rfl, show (addr + 0#64) = addr by simp,
      map_eq_pure_bind, bind_assoc, pure_bind, bind_pure, Sail.BitVec.castWidth_eq,
          oneIteration] <;> rfl

private theorem rawReplicate_eq (sz : StructureSize) (load : Bool) (index : Int) (rt : Fin 32)
    (addr : BitVec 64)
    (acc : AccessDescriptor) (seed : BitVec 128) (element : BitVec sz.lane.bits) :
    rawSingleTransfer sz.bits sz.lane.bits index (structureOp load) true addr acc rt.val seed
        element =
      (do replicateModel sz rt addr acc; pure (BitVec.ofNat 64 sz.lane.bytes) : SailM (BitVec 64)) := by
  obtain ⟨q, lane⟩ := sz
  cases q <;> cases lane <;>
    simp only [rawSingleTransfer, replicateModel, repeatedLane, StructureSize.bits,
               StructureSize.elements,
      StructureLaneSize.bits, StructureLaneSize.bytes, Nat.reduceMul, Bool.false_eq_true,
          Bool.true_eq, ↓reduceIte,
      show (Sail.Int.toNatChecked ((1 : Int) - 1)) = 0 by rfl,
      show (addr + 0#64) = addr by simp, map_eq_pure_bind, bind_assoc, pure_bind, bind_pure,
      Sail.BitVec.castWidth_eq, oneIteration] <;> rfl

private theorem transfer_run (load : Bool) (format : SingleStructureFormat load) (rn : BitVec 5)
    (post : Option (BitVec 5)) (rt : Fin 32) (base : BitVec 64) (acc : AccessDescriptor)
    (s : State) (ready : ReadyBtiStep.ExecutionConfig s.regs) :
    EStateM.bind (transferModel load format rt base acc) (structureExitModel rn post base) s =
      (transferProg load format rt base acc (structureExitProg rn post base)).run s := by
  cases format with
  | lane width index =>
    let full : StructureSize := ⟨true, width⟩
    let offset := BitVec.ofNat 64 width.bytes
    cases load
    · simp only [transferModel, laneTransferModel, Bool.false_eq_true, Bool.true_eq, ↓reduceIte,
                 bind_pure]
      change ((storeStructureLaneModel full index.val rt.val base acc >>= fun _ => pure offset) >>=
        structureExitModel rn post base) s = _
      simp only [bind_assoc, pure_bind]
      exact storeStructureLane_runWith full index.val index.isLt rt base acc _ _ s
        (fun v t h => structureExit_run rn post base offset t (fun _ =>
          store_ok_el0 base width.bytes acc v s t h ready.el0))
    · simp only [transferModel, laneTransferModel, Bool.false_eq_true, Bool.true_eq, ↓reduceIte,
                 bind_pure]
      change ((loadStructureLaneModel full index.val rt.val base acc >>= fun _ => pure offset) >>=
        structureExitModel rn post base) s = _
      simp only [bind_assoc, pure_bind]
      exact loadStructureLane_run full index.val index.isLt rt base acc _ _ s ready
        (fun _ t h => structureExit_run rn post base offset t (fun _ => h.el0))
  | replicate sz =>
    change ((replicateModel sz rt base acc >>= fun _ => pure (BitVec.ofNat 64 sz.lane.bytes)) >>=
      structureExitModel rn post base) s = _
    simp only [bind_assoc, pure_bind]
    exact readReplicate_run sz rt base acc _ _ s ready
      (fun t h => structureExit_run rn post base _ t (fun _ => h.el0))

private theorem singleBody_run (load : Bool) (format : SingleStructureFormat load) (rn : BitVec 5)
    (post : Option (BitVec 5)) (rt : Fin 32) (s : State) (ready : MemReady s) :
    singleBody load format rn post rt s =
      (BtiStep.bumps [4335, 4336,
                      4337] <| accASIMDProg (structureOp load) false (structureTag rn post)
        (fun acc => baseProg rn fun base => transferProg load format rt base acc
         (structureExitProg rn post base))).run s := by
  let drawn := bumpState 4337 (bumpState 4336 (bumpState 4335 s))
  have same : drawn.regs = s.regs := by simp only [drawn, bump_regs]
  simp only [singleBody, Bind.bind, EStateM.bind, occLabel_run, BtiStep.bumps, List.foldr,
    Prog.run_bump, PreSail.undefined_bitvector_at, PreSail.chooseAt, get, getThe, MonadStateOf.get,
    EStateM.get, Pure.pure, EStateM.pure]
  apply structureAccess_run load rn (structureTag rn post) _ _ drawn
      (structureMemReady_restate ready same)
  intro acc base t kept
  exact transfer_run load format rn post rt base acc t
    (structureConfig t (structureMemReady_restate ready (kept.trans same)))

theorem singleStructure_run (load : Bool) (format : SingleStructureFormat load) (rn : BitVec 5)
    (post : Option (BitVec 5)) (rt : Fin 32) (s : State) (ready : MemReady s) :
    singleStructureModel load format rn post rt s = (singleStructureProg load format rn post rt).run
        s :=
      by
  rw [singleStructureProg, structureBaseProg,
      ← checkAdvSimd_run _ s ready.el0 ready.noAArch32Above ready.aa64el0]
  unfold singleStructureModel CheckFPAdvSIMDEnabled64
  cases h : AArch64_CheckFPAdvSIMDEnabled () s with
  | error err out => simp only [Bind.bind, EStateM.bind, h]
  | ok value out =>
    cases value
    have kept := checkAdvSimd_regs s out ready.el0 ready.noAArch32Above ready.aa64el0 h
    simp only [Bind.bind, EStateM.bind, h]
    exact singleBody_run load format rn post rt out (structureMemReady_restate ready kept)

private theorem rawFinish_eq (rn : BitVec 5) (post : Option (BitVec 5)) (unused : Int) :
    rawFinish rn.toNat (post.elim unused (fun rm => rm.toNat)) post.isSome =
      structureExitModel rn post := by
  funext base stride
  cases post with
  | none =>
    simp only [rawFinish, structureExitModel, structureSPEModel, Option.isSome_none, Option.elim,
      Bool.false_eq_true, ↓reduceIte, bind_pure_unit]
  | some rm =>
    rw [← structurePostExit_syntax]
    simp only [rawFinish, Option.isSome_some, Option.elim, Bool.true_eq, ↓reduceIte, bind_assoc] <;>
        rfl

private theorem rawPrefix_exact (datasize esize : Nat) (index unused : Int) (memop : MemOp)
    (rn : BitVec 5) (replicate : Bool) (rt : Fin 32) (post : Option (BitVec 5)) :
    execute_aarch64_instrs_memory_vector_single_no_wb datasize esize index
      (post.elim unused (fun rm => rm.toNat)) memop rn.toNat false replicate 1 rt.val
      (structureTag rn post) post.isSome =
    rawPrefix datasize esize index memop rn.toNat replicate rt.val (structureTag rn post)
      (structureExitModel rn post) := by
  rw [← rawFinish_eq rn post unused]
  rfl

private theorem castSeed (width : Nat) (label : ChoiceLabel) :
    (Sail.BitVec.castWidth (m := width) <$> undefined_bitvector_at label
     (Sail.Int.toNatChecked (width : Int))) =
      undefined_bitvector_at label width := by
  rw [map_eq_pure_bind]
  change (undefined_bitvector_at label width >>= fun v => pure (Sail.BitVec.castWidth v)) = _
  simp only [Sail.BitVec.castWidth_eq, bind_pure]

theorem singleRaw_eq (quad load : Bool) (format : SingleStructureFormat load) (rn : BitVec 5)
    (post : Option (BitVec 5)) (rt : Fin 32) (unused ignoredIndex : Int) :
    singleRawModel quad load format rn post rt unused ignoredIndex =
      singleStructureModel load format rn post rt := by
  cases format with
  | lane width index =>
    let sz : StructureSize := ⟨quad, width⟩
    have pass (a : BitVec 64) (acc : AccessDescriptor) (seed : BitVec 128) (e : BitVec width.bits) :
        rawSingleTransfer (StructureSize.bits ⟨quad,
                                               width⟩) width.bits index.val (structureOp load) false
                                               a acc rt.val seed e =
          transferModel load (.lane width index) rt a acc :=
            rawLane_eq sz load index.val rt a acc seed e
    simp only [singleRawModel, rawPrefix_exact, rawPrefix, singleStructureModel, singleBody,
               formatLane,
      castSeed, vectorBaseModel, pass, bind_assoc, pure_bind, beq_iff_eq, Bool.false_eq_true,
          ↓reduceIte] <;> rfl
  | replicate sz =>
    have pass (a : BitVec 64) (acc : AccessDescriptor) (seed : BitVec 128) (e : BitVec sz.lane.bits)
        :
        rawSingleTransfer sz.bits sz.lane.bits ignoredIndex (structureOp true) true a acc rt.val
            seed e =
          transferModel true (.replicate sz) rt a acc :=
            rawReplicate_eq sz true ignoredIndex rt a acc seed e
    simp only [singleRawModel, rawPrefix_exact, rawPrefix, singleStructureModel, singleBody,
               formatLane,
      castSeed, vectorBaseModel, pass, bind_assoc, pure_bind, beq_iff_eq, Bool.false_eq_true,
          ↓reduceIte] <;> rfl

theorem singleStructure_reads (load : Bool) (format : SingleStructureFormat load) (rn : BitVec 5)
    (post : Option (BitVec 5)) (rt : Fin 32) :
    (singleStructureProg load format rn post rt).Reads vectorMemoryReads := by
  apply structureBase_reads
  intro acc base
  have finish := structureExit_reads rn post base
  cases format with
  | lane width index =>
    cases load
    · exact .peek (readVectorState rt 128) (fun _ => .call (by intros; rfl) (fun _ => finish _))
    · exact .peek (readVectorState rt 128) (fun current => .call (by intros; rfl) (fun lane =>
        Prog.thenProg_reads
            (vectorWrite_reads rt (structureElemPut ⟨true,
                                                     width⟩ index.val current lane)) (finish _)))
  | replicate sz =>
    exact .call (by intros; rfl) (fun lane =>
      Prog.thenProg_reads (vectorWrite_reads rt (repeatedLane sz lane)) (finish _))

theorem singleStructure_effects (load : Bool) (format : SingleStructureFormat load) (rn : BitVec 5)
    (post : Option (BitVec 5)) (rt : Fin 32) :
    StructureEffectsAt load post.isSome (singleStructureProg load format rn post rt) := by
  have writesZ : Loc.z rt ∈ structureWrites true post.isSome := by
    cases post <;> exact List.mem_append_left _ (by simp [vectorWrites])
  apply structureBase_effects
  intro acc base
  have finish := structureExit_effects load rn post base
  have write {n : Nat} (v : BitVec n) : StructureEffectsAt true post.isSome
      (SimdReg.writeV rt fun _ => v) :=
    SimdReg.writeV_effects _ _ writesZ (by decide)
  have append (p q : Prog) (hp : StructureEffectsAt true post.isSome p)
      (hq : StructureEffectsAt true post.isSome q) : StructureEffectsAt true post.isSome
          (p.thenProg q) :=
    ⟨Prog.thenProg_writes hp.writes hq.writes, Prog.thenProg_calls hp.calls hq.calls,
      Prog.thenProg_choiceSites hp.choices hq.choices⟩
  cases format with
  | lane width index =>
    cases load
    · exact .peek (fun _ => .call (fun _ => (by decide : CallKind.write ∈ structureCalls false))
                   (fun _ => finish _))
    · exact .peek (fun current => .call (fun _ =>
                                         (by decide : CallKind.read ∈ structureCalls true))
                                         (fun lane =>
        append _ _ (write (structureElemPut ⟨true, width⟩ index.val current lane)) (finish _)))
  | replicate sz =>
    exact .call (fun _ => (by decide : CallKind.read ∈ structureCalls true)) (fun lane =>
      append _ _ (write (repeatedLane sz lane)) (finish _))





end IsaWitness.Std.LdstKit
