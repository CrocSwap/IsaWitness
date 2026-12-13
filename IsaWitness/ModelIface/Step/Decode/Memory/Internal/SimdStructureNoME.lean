/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDStructureAccess.Defs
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
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.SimdFpMemoryNoME
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.VectorResultNoME

public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StorePair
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
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StoreProof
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
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.EodCases
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.EodCases
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.EodCases.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.BigEndian
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.BigEndian.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Effects
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Effects.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Ordered
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Ordered.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Reads
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Reads.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.WbDecode
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.WbDecode.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Writeback
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Writeback.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescAtomicEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Atomic
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AtomicReads
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Exclusive
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescAtomicEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.Atomic
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.Exclusive
public import IsaWitness.ModelIface.Core.Tools.Pilot.ModelInterfaceGenerator
public import IsaWitness.Arch.Interface.UserView
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.Choice.Defs.DeadDraw
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Choice.Defs.DeadDraw
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Tactic
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Closure.RL
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Closure.WKeep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.Tools.ReadCongr.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Tools.ReadCongr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.UserView.LocAlg.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Comm
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Copy
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Comm.Field
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LdrNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.SimdFpMemoryNoME
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.Outcome
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.UserView IsaWitness.Std.Regime
open IsaWitness.Std.Mem IsaWitness.Std.Mem.Store IsaWitness.Std.SimdReg IsaWitness.Std.SimdLength
    IsaWitness.Std.VectorEnable IsaWitness.Std.SimdAccess

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false

/-- Erase the SIMD vector data while retaining the complete non-vector register state. -/
def withoutVectorRegs (r : Regs) : Regs := {r with _Z := default}

private theorem bumpsState_mem (sites : List Nat) (s : State) : (BtiStep.bumpsState sites s).mem =
    s.mem :=
  by
  induction sites generalizing s with
  | nil => rfl
  | cons site rest ih =>
    change (BtiStep.bumpsState rest (bumpState site s)).mem = s.mem
    exact ih _

private theorem storeVectorFrame {bits : Nat} (rt : Fin 32) (value : Regs → BitVec bits)
    (length : Regs → Int) (s : State) :
    ∃ t, (storeWith rt (fun u => value u.regs) length).run s = .ok () t ∧
      t.mem = s.mem ∧ withoutVectorRegs t.regs = withoutVectorRegs s.regs := by
  obtain ⟨draw, actual⟩ := undef_pure .bool trivial (nextLabel 514 s) (bumpState 514 s)
  simp only [storeWith, Prog.run_choose, actual]
  exact ⟨_, rfl, rfl, rfl⟩

theorem vectorWriter_frame {bits : Nat} (rt : Fin 32) (value : Regs → BitVec bits) (s : State) :
    ∃ t, (writeV rt value).run s = .ok () t ∧
      t.mem = s.mem ∧ withoutVectorRegs t.regs = withoutVectorRegs s.regs := by
  have stable (stream : Bool) :
      let t := BtiStep.bumpsState (lengthSites stream s.regs) s
      let u := BtiStep.bumpsState (activePlan t.regs).2 t
      ∃ final,
        (storeWith rt (fun st => value st.regs)
         (fun r => if (activePlan t.regs).1 then lengthAt r else 128)).run u =
          .ok () final ∧ final.mem = s.mem ∧ withoutVectorRegs final.regs = withoutVectorRegs s.regs
              :=
            by
    intro t u
    obtain ⟨final, completed, memory, regs⟩ := storeVectorFrame rt value _ u
    exact ⟨final, completed, memory.trans ((bumpsState_mem _ _).trans (bumpsState_mem _ _)),
      regs.trans
          (congrArg withoutVectorRegs
           ((BtiStep.bumpsState_regs _ _).trans (BtiStep.bumpsState_regs _ _)))⟩
  simp only [writeV, testRegs, Prog.run_test]
  split
  · rw [lengthSetup_run, askEnabled_run]
    exact stable true
  · rw [lengthSetup_run, askEnabled_run]
    exact stable false

/-- A single lane either completes with the loop invariant or takes the actual exception. -/
def StructureLaneOutcome (sz : StructureSize) (load : Bool) (addr : BitVec 64)
    (acc : AccessDescriptor) (e : Nat) (rt : Fin 32) (s : State) (Stable : State → Prop) : Prop :=
  if load then
    (∃ lane t, Mem_read addr sz.lane.bytes acc s = .ok lane t ∧ Stable t) ∨
      ∃ t, Mem_read addr sz.lane.bytes acc s = .error (.User (.Error_ExceptionTaken ())) t
  else
    let v := structureElemRead sz e (SimdReg.readV rt sz.bits s.regs)
    (∃ t, Mem_set addr sz.lane.bytes acc v s = .ok () t ∧ Stable t) ∨
      ∃ t, Mem_set addr sz.lane.bytes acc v s = .error (.User (.Error_ExceptionTaken ())) t

theorem structureElement_checked (sz : StructureSize) (load : Bool) (base : BitVec 64)
    (acc : AccessDescriptor) (e : Nat) (cursor : StructureCursor) (k : StructureCursor → Prog)
    (s : State) (Stable : State → Prop)
    (access : StructureLaneOutcome sz load (base + cursor.1) acc e cursor.2 s Stable)
    (vectorFrame : ∀ t u, Stable t → u.mem = t.mem → withoutVectorRegs u.regs = withoutVectorRegs
     t.regs → Stable u)
    (next : ∀ t, Stable t → Checked
      ((k (BitVec.addInt cursor.1 sz.lane.bytes, rotateRegister cursor.2 1)).run t)) :
    Checked ((elementProg sz load base acc e cursor k).run s) := by
  cases load
  · simp only [elementProg, Bool.false_eq_true, ite_false, storeStructureLane, Prog.run_peek,
               Prog.run_call, Call.run, Mem.Call.run]
    rcases access with ⟨t, completed, valid⟩ | ⟨t, fault⟩
    · simpa only [completed] using next t valid
    · exact checkedOfTaken (state := t) (by simp only [fault])
  · simp only [elementProg, ite_true, loadStructureLane, Prog.run_peek, Prog.run_call, Call.run,
               Mem.Call.run]
    rcases access with ⟨lane, t, completed, valid⟩ | ⟨t, fault⟩
    · obtain ⟨u, written, mem, regs⟩ := vectorWriter_frame cursor.2
        (fun _ => structureElemPut sz e (SimdReg.readV cursor.2 sz.bits s.regs) lane) t
      simpa only [completed, Prog.thenProg_run,
                  bind_okS written] using next u (vectorFrame t u valid mem regs)
    · exact checkedOfTaken (state := t) (by simp only [fault])


/-- The offset of a structure lane from the selected base address. -/
def structureLaneOffset (sz : StructureSize) (i : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (i * sz.lane.bytes)

private theorem structureLaneOffset_next (sz : StructureSize) (i : Nat) :
    BitVec.addInt (structureLaneOffset sz i) sz.lane.bytes = structureLaneOffset sz (i + 1) := by
  rw [addInt_natCast]
  simp only [structureLaneOffset, Nat.add_mul, Nat.one_mul, BitVec.ofNat_add]

private theorem structureRegisterRange_checked (sz : StructureSize) (load : Bool)
    (base : BitVec 64) (acc : AccessDescriptor) (e limit : Nat)
    (Stable : State → Prop)
    (read : ∀ i < limit, ∀ rt t, Stable t →
      StructureLaneOutcome sz load (base + structureLaneOffset sz i) acc e rt t Stable)
    (vectorFrame : ∀ t u, Stable t → u.mem = t.mem → withoutVectorRegs u.regs = withoutVectorRegs
     t.regs → Stable u)
    (count start i : Nat) (rt : Fin 32) (k : StructureCursor → Prog) (s : State)
    (stable : Stable s) (bound : i + count ≤ limit)
    (finish : ∀ r t, Stable t → Checked ((k (structureLaneOffset sz (i + count), r)).run t)) :
    Checked ((RangeTransfer.programFrom start count (fun _ => elementProg sz load base acc e)
      (structureLaneOffset sz i, rt) k).run s) := by
  induction count generalizing start i rt s with
  | zero => exact finish rt s stable
  | succ count ih =>
    simp only [RangeTransfer.programFrom]
    have ihBound : i < limit := by omega
    refine structureElement_checked sz load base acc e (structureLaneOffset sz i, rt)
      (fun cursor => RangeTransfer.programFrom (start + 1) count
        (fun _ => elementProg sz load base acc e) cursor k) s Stable
      (read i ihBound rt s stable) vectorFrame ?_
    intro t keeps
    dsimp only
    rw [structureLaneOffset_next]
    refine ih (start + 1) (i + 1) _ t keeps (by omega) ?_
    intro r u valid
    simpa only [show i + 1 + count = i + (count + 1) by omega] using finish r u valid

private theorem structureElementRange_checked (sz : StructureSize) (load : Bool) (base : BitVec 64)
    (acc : AccessDescriptor) (registers limit : Nat) (rt : Fin 32) (Stable : State → Prop)
    (read : ∀ i < limit, ∀ e r t, Stable t →
      StructureLaneOutcome sz load (base + structureLaneOffset sz i) acc e r t Stable)
    (vectorFrame : ∀ t u, Stable t → u.mem = t.mem → withoutVectorRegs u.regs = withoutVectorRegs
     t.regs → Stable u)
    (count start i : Nat) (k : BitVec 64 → Prog) (s : State) (stable : Stable s)
    (bound : i + count * registers ≤ limit)
    (finish : ∀ t, Stable t → Checked ((k (structureLaneOffset sz (i + count * registers))).run t))
        :
    Checked ((RangeTransfer.programFrom start count
      (fun e a rest => structureRegisters sz load base acc registers e (a, rt)
       (fun cursor => rest cursor.1))
      (structureLaneOffset sz i) k).run s) := by
  induction count generalizing start i s with
  | zero => simpa only [RangeTransfer.programFrom, Nat.zero_mul, Nat.add_zero] using finish s stable
  | succ count ih =>
    simp only [RangeTransfer.programFrom, structureRegisters, RangeTransfer.program]
    refine structureRegisterRange_checked sz load base acc start limit Stable
      (fun j bound r t valid => read j bound start r t valid) vectorFrame registers 0 i rt _ s
          stable (by
        rw [Nat.succ_mul] at bound
        omega) ?_
    intro _ t valid
    refine ih (start + 1) (i + registers) t valid (by rw [Nat.succ_mul] at bound; omega) ?_
    intro u kept
    simpa only
        [show i + registers + count * registers = i + (count + 1) * registers by rw [Nat.succ_mul]; omega]
      using finish u kept

private theorem structureRepeatRange_checked (sz : StructureSize) (load : Bool) (base : BitVec 64)
    (acc : AccessDescriptor) (registers limit : Nat) (rt : Fin 32) (Stable : State → Prop)
    (read : ∀ i < limit, ∀ e r t, Stable t →
      StructureLaneOutcome sz load (base + structureLaneOffset sz i) acc e r t Stable)
    (vectorFrame : ∀ t u, Stable t → u.mem = t.mem → withoutVectorRegs u.regs = withoutVectorRegs
     t.regs → Stable u)
    (count start i : Nat) (k : BitVec 64 → Prog) (s : State) (stable : Stable s)
    (bound : i + count * (sz.elements * registers) ≤ limit)
    (finish : ∀ t, Stable t → Checked
     ((k (structureLaneOffset sz (i + count * (sz.elements * registers)))).run t)) :
    Checked ((RangeTransfer.programFrom start count
      (fun r a rest => structureElements sz load base acc registers (rotateRegister rt r) a rest)
      (structureLaneOffset sz i) k).run s) := by
  induction count generalizing start i s with
  | zero => simpa only [RangeTransfer.programFrom, Nat.zero_mul, Nat.add_zero] using finish s stable
  | succ count ih =>
    simp only [RangeTransfer.programFrom, structureElements, RangeTransfer.program]
    refine structureElementRange_checked sz load base acc registers limit (rotateRegister rt start)
        Stable
      read vectorFrame sz.elements 0 i _ s stable (by rw [Nat.succ_mul] at bound; omega) ?_
    intro t valid
    refine ih (start + 1) (i + sz.elements * registers) t valid
        (by rw [Nat.succ_mul] at bound; omega) ?_
    intro u kept
    simpa only [show i + sz.elements * registers + count * (sz.elements * registers) =
      i + (count + 1) * (sz.elements * registers) by rw [Nat.succ_mul]; omega] using finish u kept

/-- The exact structure loop visits only its own lanes and stops on an actual taken exception. -/
theorem structureTransfers_noME (sz : StructureSize) (shape : StructureShape) (load : Bool)
    (base : BitVec 64) (acc : AccessDescriptor) (rt : Fin 32) (k : BitVec 64 → Prog) (s : State)
        (Stable : State → Prop)
    (stable : Stable s)
    (read : ∀ i < shape.repeats * (sz.elements * shape.registers), ∀ e r t, Stable t →
      StructureLaneOutcome sz load (base + structureLaneOffset sz i) acc e r t Stable)
    (vectorFrame : ∀ t u, Stable t → u.mem = t.mem → withoutVectorRegs u.regs = withoutVectorRegs
     t.regs → Stable u)
    (finish : ∀ addr t, Stable t → ∃ u, (k addr).run t = .ok () u) :
    NoME (structureTransfers sz shape load base acc rt 0#64 k).run s ∧
      NoSee ((structureTransfers sz shape load base acc rt 0#64 k).run s) := by
  apply noME_noSee_of_checked
  rw [show (0#64) = structureLaneOffset sz 0 by simp [structureLaneOffset]]
  unfold structureTransfers RangeTransfer.program
  exact structureRepeatRange_checked sz load base acc shape.registers _ rt Stable read vectorFrame
    shape.repeats 0 0 k s stable (by simp only [Nat.zero_add, Nat.le_refl]) (fun t valid => by
      obtain ⟨u, done⟩ := finish _ t valid
      exact checkedOfOk done)


noncomputable def structureAccessDescriptor (sites : List Nat) (load : Bool) (tag : Bool)
    (s : State) : AccessDescriptor :=
  let desc := BtiStep.bumpsState sites s
  accASIMD0 (structureOp load) false tag (adDraw desc) desc.regs

noncomputable def structureAccessBaseState (sites : List Nat) (s : State) : State :=
  let desc := BtiStep.bumpsState sites s
  skipState (accVectorSites desc.regs) (bumpState 769 desc)

theorem structureAccessBaseState_regs (sites : List Nat) (s : State) :
    (structureAccessBaseState sites s).regs = s.regs := by
  simp only [structureAccessBaseState, skipState_regs, bump_regs, BtiStep.bumpsState_regs]

theorem structureBase_noME (sites : List Nat) (load : Bool) (rn : BitVec 5) (tag : Bool)
    (k : AccessDescriptor → BitVec 64 → Prog) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (fp : AdvSimdAccessEdge s)
    (stack : ∀ t, AArch64_CheckFPAdvSIMDEnabled () s = .ok () t →
      LoadStackEntry rn (structureAccessBaseState sites t))
    (payload : ∀ t address before, AArch64_CheckFPAdvSIMDEnabled () s = .ok () t →
      SimdMemoryAddress rn (structureAccessBaseState sites t) address before →
      let p := k (structureAccessDescriptor sites load tag t) address
      NoME p.run before ∧ NoSee (p.run before)) :
    NoME (structureBaseProg sites load rn tag k).run s ∧ NoSee
        ((structureBaseProg sites load rn tag k).run s) :=
      by
  unfold structureBaseProg
  refine outcomes_of_eq (checkAdvSimd_run _ s cfg.el0 cfg.noAArch32Above cfg.aa64el0).symm
    (sailBind_noME_noSee _ _ _ ((advSimdAccessEdge_iff s).1 fp) ?_)
  intro value t enabled
  cases value
  apply noME_noSee_of_checked
  simp only [BtiStep.run_bumps, accASIMDProg_run]
  exact baseProg_checked rn _ (structureAccessBaseState sites t) (stack t enabled)
    (fun isSP aligned => checked_of_noME_noSee
     (payload t _ _ enabled (.inl ⟨isSP, aligned, rfl, rfl⟩)))
    (fun isGPR => checked_of_noME_noSee (payload t _ _ enabled (.inr ⟨isGPR, rfl, rfl⟩)))

theorem structureExit_returns (rn : BitVec 5) (post : Option (BitVec 5)) (base stride : BitVec 64)
    (s : State) :
    ∃ t, (structureExitProg rn post base stride).run s = .ok () t := by
  cases post with
  | none => exact simdSpeTail_returns s
  | some rm =>
    obtain ⟨before, profiled⟩ := simdSpeTail_returns s
    simp only [structureExitProg, Prog.thenProg_run, bind_okS profiled, postProg]
    split
    · simp only [writeBaseProg]
      split <;> exact ⟨_, rfl⟩
    · simp only [Prog.run_peek, writeBaseProg]
      split <;> exact ⟨_, rfl⟩

end IsaWitness.Std.UserView.Decode

end
