/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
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
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Align
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Align.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.PairFrames
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.SIMDFP
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDFP
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDFP.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDFPPair.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.SIMDFPPairFrames
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDFPPairLoad.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDFPPairStore.Defs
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
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.ReadyBtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.ReadyBtiStep.Defs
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

import IsaWitness.ModelIface.Step.Decode.Forms.Internal.SimdFpSignedNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.SimdFpMemoryNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LdrNoME
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.VectorResultNoME
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.Outcome
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.UserView IsaWitness.Std.Regime
open IsaWitness.Std.Mem IsaWitness.Std.Forms.SimdFpPair

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false

private theorem vectorPairWrite_returns (rt rt2 : Fin 32) {bits : Nat} (left right : BitVec bits)
    (tail : Prog) (s : State) (finish : ∀ t, ∃ u, tail.run t = .ok () u) :
    ∃ t, (writeVectorPair rt rt2 left right tail).run s = .ok () t := by
  obtain ⟨t, first⟩ := vectorWriter_returns rt (fun _ => left) s
  obtain ⟨u, second⟩ := vectorWriter_returns rt2 (fun _ => right) t
  obtain ⟨final, done⟩ := finish u
  refine ⟨final, ?_⟩
  simp only [writeVectorPair, Prog.thenProg_run]
  rw [bind_okS first, Prog.thenProg_run]
  exact (bind_okS second).trans done

private theorem pairUnknown_returns (size : VectorTransferSize) (unknown : Bool)
    (left right : BitVec size.bits)
    (k : BitVec size.bits → BitVec size.bits → Prog) (s : State)
    (finish : ∀ v w t, ∃ u, (k v w).run t = .ok () u) :
    ∃ t, (pairUnknown size unknown left right k).run s = .ok () t := by
  cases unknown
  · exact finish left right s
  · obtain ⟨v, first⟩ := undef_pure (.bits size.bits) trivial (nextLabel 6 s) (bumpState 6 s)
    obtain ⟨w,
            second⟩ := undef_pure (.bits size.bits) trivial (nextLabel 6 (bumpState 6 s)) (bumpState
                6 (bumpState 6 s))
    simp only [pairUnknown, ite_true, Prog.run_choose, first, second]
    exact finish v w _

/-- The actual two scalar reads of a SIMD/FP pair. The second begins in the first read's post-state.
    -/
def SimdPairReadOutcomes (size : VectorTransferSize) (va : BitVec 64) (acc : AccessDescriptor)
    (s : State) : Prop :=
  let first := Mem_read (BitVec.addInt va 0) size.bytes acc
  let second := Mem_read (BitVec.addInt va (size.bytes : Int)) size.bytes acc
  ((∃ value t, first s = .ok value t) ∨ ∃ t, first s = .error (.User (.Error_ExceptionTaken ())) t)
      ∧
    (∀ value t, first s = .ok value t →
      (∃ other u, second t = .ok other u) ∨ ∃ u, second t = .error
          (.User (.Error_ExceptionTaken ())) u)

private theorem readVectorPair_checked (size : VectorTransferSize) (va : BitVec 64)
    (acc : AccessDescriptor)
    (k : BitVec size.bits → BitVec size.bits → Prog) (s : State)
    (memory : SimdPairReadOutcomes size va acc s)
    (finish : ∀ v w t, ∃ u, (k v w).run t = .ok () u) :
    Checked ((readVectorPair size va acc k).run s) := by
  have ⟨first, second⟩ := memory
  simp only [readVectorPair, Prog.run_call, Call.run, Mem.Call.run]
  rcases first with ⟨v, t, left⟩ | ⟨t, left⟩
  · simp only [left]
    rcases second v t left with ⟨w, u, right⟩ | ⟨u, right⟩
    · obtain ⟨final, done⟩ := finish v w u
      exact checkedOfOk (value := ()) (state := final) (by simp only [right, done])
    · exact checkedOfTaken (state := u) (by simp only [right])
  · exact checkedOfTaken (state := t) (by simp only [left])

/-- The actual ordered writes of a SIMD/FP pair, with both source values captured at entry. -/
def SimdPairStoreOutcomes (size : VectorTransferSize) (rt rt2 : Fin 32) (va : BitVec 64)
    (acc : AccessDescriptor) (s : State) : Prop :=
  let first := Mem_set (BitVec.addInt va 0) size.bytes acc (SimdReg.readV rt size.bits s.regs)
  let second := Mem_set (BitVec.addInt va (size.bytes : Int)) size.bytes acc
      (SimdReg.readV rt2 size.bits s.regs)
  ((∃ t, first s = .ok () t) ∨ ∃ t, first s = .error (.User (.Error_ExceptionTaken ())) t) ∧
    (∀ t, first s = .ok () t →
      (∃ u, second t = .ok () u) ∨ ∃ u, second t = .error (.User (.Error_ExceptionTaken ())) u)

private theorem storeVectorPair_checked (size : VectorTransferSize) (rt rt2 : Fin 32)
    (va : BitVec 64)
    (acc : AccessDescriptor) (tail : Prog) (s : State)
        (memory : SimdPairStoreOutcomes size rt rt2 va acc s)
    (finish : ∀ t, ∃ u, tail.run t = .ok () u) :
    Checked ((storeVectorPair size rt rt2 va acc tail).run s) := by
  have ⟨first, second⟩ := memory
  simp only [storeVectorPair, Prog.run_peek, Prog.run_call, Call.run, Mem.Call.run]
  rcases first with ⟨t, left⟩ | ⟨t, left⟩
  · simp only [left]
    rcases second t left with ⟨u, right⟩ | ⟨u, right⟩
    · obtain ⟨final, done⟩ := finish u
      exact checkedOfOk (value := ()) (state := final) (by simp only [right, done])
    · exact checkedOfTaken (state := u) (by simp only [right])
  · exact checkedOfTaken (state := t) (by simp only [left])

/-- The post-FP descriptor draw state for an AdvSIMD pair. -/
noncomputable def vectorPairDescriptorState (mode : VectorPairAddressing) (s : State) : State :=
  BtiStep.bumpsState mode.sites s

/-- The actual SIMD/FP pair descriptor, including its temporal hint and SP tag-check choice. -/
noncomputable def vectorPairAccess (mode : VectorPairAddressing) (op : MemOp) (rn : BitVec 5)
    (s : State) : AccessDescriptor :=
  let desc := vectorPairDescriptorState mode s
  accASIMD0 op mode.nonTemp (mode.writeback || rn.toNat != 31) (adDraw desc) desc.regs

noncomputable def vectorPairBaseState (mode : VectorPairAddressing) (s : State) : State :=
  let desc := vectorPairDescriptorState mode s
  skipState (accVectorSites desc.regs) (bumpState 769 desc)

theorem vectorPairBaseState_regs (mode : VectorPairAddressing) (s : State) :
    (vectorPairBaseState mode s).regs = s.regs := by
  simp only [vectorPairBaseState, vectorPairDescriptorState, skipState_regs, bump_regs,
             BtiStep.bumpsState_regs]

private theorem simdPairPrefix_noME (mode : VectorPairAddressing) (op : MemOp) (rn : BitVec 5)
    (k : AccessDescriptor → BitVec 64 → Prog) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (fp : FpAccessEdge s)
    (stack : ∀ t, AArch64_CheckFPEnabled () s = .ok () t → LoadStackEntry rn
     (vectorPairBaseState mode t))
    (memory : ∀ t address before, AArch64_CheckFPEnabled () s = .ok () t →
      SimdMemoryAddress rn (vectorPairBaseState mode t) address before →
      Checked ((k (vectorPairAccess mode op rn t) address).run before)) :
    NoME (pairPrefix mode op rn k).run s ∧ NoSee ((pairPrefix mode op rn k).run s) := by
  unfold pairPrefix
  apply fpCheckProgram_noME _ s cfg fp
  intro t enabled
  apply noME_noSee_of_checked
  simp only [BtiStep.run_bumps, accASIMDProg_run]
  refine baseProg_checked rn _ (vectorPairBaseState mode t) (stack t enabled) ?_ ?_
  · intro sp good
    exact memory t _ _ enabled (.inl ⟨sp, good, rfl, rfl⟩)
  · intro gpr
    exact memory t _ _ enabled (.inr ⟨gpr, rfl, rfl⟩)

theorem ldrVectorPair_noME (mode : VectorPairAddressing) (size : VectorPairSize) (rn : BitVec 5)
    (rt rt2 : Fin 32) (offset : BitVec 64) (unknown : Bool) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (fp : FpAccessEdge s)
    (stack : ∀ t, AArch64_CheckFPEnabled () s = .ok () t → LoadStackEntry rn
     (vectorPairBaseState mode t))
    (memory : ∀ t address before, AArch64_CheckFPEnabled () s = .ok () t →
      SimdMemoryAddress rn (vectorPairBaseState mode t) address before →
      SimdPairReadOutcomes size.transfer (mode.accessAddress address offset)
          (vectorPairAccess mode .MemOp_LOAD rn t) before) :
    NoME (ldrVectorPairProg mode size rn rt rt2 offset unknown).run s ∧
      NoSee ((ldrVectorPairProg mode size rn rt rt2 offset unknown).run s) := by
  apply simdPairPrefix_noME mode .MemOp_LOAD rn _ s cfg fp stack
  intro t address before enabled base
  apply readVectorPair_checked _ _ _ _ before (memory t address before enabled base)
  intro v w state
  apply pairUnknown_returns
  intro v w u
  exact vectorPairWrite_returns rt rt2 v w _ u (vectorPairExit_returns mode rn (address + offset))

theorem strVectorPair_noME (mode : VectorPairAddressing) (size : VectorPairSize) (rn : BitVec 5)
    (rt rt2 : Fin 32) (offset : BitVec 64) (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs)
        (fp : FpAccessEdge s)
    (stack : ∀ t, AArch64_CheckFPEnabled () s = .ok () t → LoadStackEntry rn
     (vectorPairBaseState mode t))
    (memory : ∀ t address before, AArch64_CheckFPEnabled () s = .ok () t →
      SimdMemoryAddress rn (vectorPairBaseState mode t) address before →
      SimdPairStoreOutcomes size.transfer rt rt2 (mode.accessAddress address offset)
          (vectorPairAccess mode .MemOp_STORE rn t) before) :
    NoME (strVectorPairProg mode size rn rt rt2 offset).run s ∧
      NoSee ((strVectorPairProg mode size rn rt rt2 offset).run s) := by
  apply simdPairPrefix_noME mode .MemOp_STORE rn _ s cfg fp stack
  intro t address before enabled base
  exact storeVectorPair_checked _ _ _ _ _ _ _ (memory t address before enabled base)
    (vectorPairExit_returns mode rn (address + offset))


/-- The exact end-of-decode state after the duplicate-target constraint draw. -/
noncomputable def vectorPairDecodeState (rt rt2 : BitVec 5) (s : State) : State :=
  if duplicates rt rt2 then bumpState 1197 s else s

theorem vectorPairDecodeState_regs (rt rt2 : BitVec 5) (s : State) :
    (vectorPairDecodeState rt rt2 s).regs = s.regs := by
  unfold vectorPairDecodeState
  split <;> rfl

theorem vectorPairLoadDecode_noME {real : Type} [SailReal real]
    (word : BitVec 32) (s : State) (off : Debug.Off s) (decoded : State)
    (mode : VectorPairAddressing) (rn rt rt2 : BitVec 5) (imm : BitVec 7) (opc : BitVec 2)
    (dispatch : __DecodeA64 (real := real) s.regs._PC.toNat word s =
      (pairDecodeProg mode rn rt rt2 imm opc (featureAt decoded.regs .FEAT_BTI)).run decoded)
    (cfg : ReadyBtiStep.ExecutionConfig decoded.regs)
    (btiInvalid : TakenBtiEdge decoded)
    (btiValid : TakenBtiEdge (vectorPairDecodeState rt rt2 decoded))
    (fp : FpAccessEdge (vectorPairDecodeState rt rt2 decoded))
    (stack : ∀ t, AArch64_CheckFPEnabled () (vectorPairDecodeState rt rt2 decoded) = .ok () t →
      LoadStackEntry rn (vectorPairBaseState mode t))
    (memory : ∀ size t address before, pairSize opc = some size →
      AArch64_CheckFPEnabled () (vectorPairDecodeState rt rt2 decoded) = .ok () t →
      SimdMemoryAddress rn (vectorPairBaseState mode t) address before →
      SimdPairReadOutcomes size.transfer (mode.accessAddress address (pairOffset size imm))
        (vectorPairAccess mode .MemOp_LOAD rn t) before) :
    NoME (__DecodeExecute (real := real) .__A64 word) s := by
  apply decodeProgram_noME word s off _ decoded dispatch
  unfold pairDecodeProg
  cases width : pairSize opc with
  | none => exact eodProgram_noME _ _ decoded rfl btiInvalid
      (fun _ => undefinedProgram_noME decoded)
  | some size =>
    let flag := featureAt decoded.regs .FEAT_BTI
    let after := vectorPairDecodeState rt rt2 decoded
    have regs : after.regs = decoded.regs := vectorPairDecodeState_regs rt rt2 decoded
    have enabled : featureAt after.regs .FEAT_BTI = flag := by rw [regs]
    have casesAt (action : PairAction) :
        let body := match action with
          | .transfer unknown => ldrVectorPairProg mode size rn (pairRegister rt) (pairRegister rt2)
              (pairOffset size imm) unknown
          | .undefined => .raise (fun _ => .Error_Undefined ())
          | .stop => .raise (fun _ => .Error_ExceptionTaken ())
        NoME (EodCases.eodW flag body).run after ∧ NoSee ((EodCases.eodW flag body).run after) := by
      apply eodProgram_noME flag _ after enabled btiValid
      intro _
      cases action with
      | transfer unknown =>
        exact ldrVectorPair_noME mode size rn _ _ _ unknown after (regs.symm ▸ cfg) fp stack
          (fun t a before pass base => memory size t a before width pass base)
      | undefined => exact undefinedProgram_noME after
      | stop => exact noME_noSee_of_checked (checkedOfTaken (state := after) rfl)
    cases overlap : duplicates rt rt2
    · simp only [pairOverlap, Bool.false_eq_true, ite_false]
      exact outcomes_of_eq
          (by simp only [after, vectorPairDecodeState, overlap, Bool.false_eq_true, ite_false,
                         flag])
        (casesAt (.transfer false))
    · have choose := undef_pure (.range 0 2) (by change (0 : Int) ≤ 2; decide)
        (nextLabel 1197 decoded) (bumpState 1197 decoded)
      obtain ⟨rank, draw⟩ := choose
      refine outcomes_of_eq (s := decoded) (t := after) ?_ (casesAt (pairAction rank))
      simp only [pairOverlap, overlap, ite_true, Prog.run_choose, draw, after,
                 vectorPairDecodeState]
      cases pairAction rank <;> rfl

/-- The execute program after selecting a SIMD/FP pair store width. -/
def vectorPairStoreProgram (mode : VectorPairAddressing) (rn rt rt2 : BitVec 5)
    (imm : BitVec 7) (opc : BitVec 2) : Prog :=
  match pairSize opc with
  | none => .raise (fun _ => .Error_Undefined ())
  | some size => strVectorPairProg mode size rn (pairRegister rt) (pairRegister rt2)
      (pairOffset size imm)

theorem vectorPairStoreDecode_noME {F real : Type} [SailReal real] {form : Form}
    {encode : F → BitVec 32} {model : F → SailM Unit}
    (dispatch : BtiStep.DecodeEq encode model form.seeIndex []) (x : F) (s : State)
    (ready : UserReady form s) (off : Debug.Off s)
    (mode : VectorPairAddressing) (rn rt rt2 : BitVec 5) (imm : BitVec 7) (opc : BitVec 2)
    (programRun : ∀ t, MemStep.MemReady t →
      model x t = (vectorPairStoreProgram mode rn rt rt2 imm opc).run t)
    (bti : TakenBtiEdge (loadDecodeState form [] s)) (fp : FpAccessEdge (loadDecodeState form [] s))
    (stack : ∀ t, AArch64_CheckFPEnabled () (loadDecodeState form [] s) = .ok () t →
      LoadStackEntry rn (vectorPairBaseState mode t))
    (memory : ∀ size t address before, pairSize opc = some size →
      AArch64_CheckFPEnabled () (loadDecodeState form [] s) = .ok () t →
      SimdMemoryAddress rn (vectorPairBaseState mode t) address before →
      SimdPairStoreOutcomes size.transfer (pairRegister rt) (pairRegister rt2)
          (mode.accessAddress address (pairOffset size imm))
        (vectorPairAccess mode .MemOp_STORE rn t) before) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine noME_a64_bti dispatch x s ready off ?_ ((takenBtiEdge_iff _).1 bti)
  let decoded := loadDecodeState form [] s
  refine outcomes_of_eq
      (programRun decoded (MemStep.memReady_decode _ _ (MemStep.memReady_of ready))) ?_
  unfold vectorPairStoreProgram
  cases width : pairSize opc with
  | none => exact undefinedProgram_noME decoded
  | some size =>
    exact strVectorPair_noME mode size rn (pairRegister rt) (pairRegister rt2) _ decoded
      (ReadyBtiStep.preparedConfig ready _ _) fp stack
      (fun t a before enabled base => memory size t a before width enabled base)

end IsaWitness.Std.UserView.Decode

end
