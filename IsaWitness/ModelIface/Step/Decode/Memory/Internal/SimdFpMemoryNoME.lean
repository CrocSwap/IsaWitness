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
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Align
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Align.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.SIMDFP
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDFP
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDFP.Defs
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
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.FpAccessNoME
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LdrNoME

import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LdrNoME
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.VectorResultNoME
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.Outcome
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Closure.UserOnly.Contracts
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Tactic
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.S1
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.Mem IsaWitness.Std.UserView
open IsaWitness.Std.Forms.AddSubShift (rd64)
open IsaWitness.Std.SimdAccess IsaWitness.Std.Kit.Closure.UserOnly IsaWitness.Std.Regime

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false

theorem checked_of_noME_noSee {α : Type} {m : SailM α} {s : State}
    (live : NoME m s ∧ NoSee (m s)) : Checked (m s) := by
  cases eq : m s with
  | ok => trivial
  | error e t =>
    obtain ⟨user, shape⟩ := noME_iff.1 live.1 e t eq
    subst e
    have h := live.2
    rw [eq] at h
    exact h

theorem simdSpeTail_returns (s : State) :
    ∃ t, speSIMDFPTail.run s = .ok () t := by
  rw [speSIMDFPTail, Prog.run_test]
  split <;> exact ⟨_, rfl⟩

theorem loadVector_noME (size : VectorTransferSize) (rt : Fin 32) (va : BitVec 64)
    (acc : AccessDescriptor) (s : State)
    (memory : (∃ value t, Mem_read va size.bytes acc s = .ok value t) ∨
      ∃ t, Mem_read va size.bytes acc s = .error (.User (.Error_ExceptionTaken ())) t) :
    NoME (loadVector size rt va acc).run s ∧ NoSee ((loadVector size rt va acc).run s) := by
  apply noME_noSee_of_checked
  simp only [loadVector, loadVectorThen, Prog.run_call, Call.run, Mem.Call.run]
  rcases memory with ⟨value, t, completed⟩ | ⟨t, fault⟩
  · obtain ⟨u, written⟩ := vectorWriter_returns rt (fun _ => value) t
    obtain ⟨final, tail⟩ := simdSpeTail_returns u
    exact checkedOfOk (value := ()) (state := final)
      (by
        simp only [completed, Prog.thenProg_run]
        exact (bind_okS written).trans tail)
  · exact checkedOfTaken (state := t) (by simp only [fault])

theorem storeVector_noME (size : VectorTransferSize) (rt : Fin 32) (va : BitVec 64)
    (acc : AccessDescriptor) (s : State)
    (memory : (∃ t, Mem_set va size.bytes acc (SimdReg.readV rt size.bits s.regs) s = .ok () t) ∨
      ∃ t, Mem_set va size.bytes acc (SimdReg.readV rt size.bits s.regs) s =
        .error (.User (.Error_ExceptionTaken ())) t) :
    NoME (storeVector size rt va acc).run s ∧ NoSee ((storeVector size rt va acc).run s) := by
  apply noME_noSee_of_checked
  simp only [storeVector, storeVectorThen, Prog.run_peek, Prog.run_call, Call.run, Mem.Call.run]
  rcases memory with ⟨t, completed⟩ | ⟨t, fault⟩
  · obtain ⟨final, tail⟩ := simdSpeTail_returns t
    exact checkedOfOk (value := ()) (state := final) (by simp only [completed, tail])
  · exact checkedOfTaken (state := t) (by simp only [fault])

private def simdDescriptorState (first second : Nat) (s : State) : State :=
  bumpState second (bumpState first s)

/-- Exact SIMD/FP descriptor produced at the two source draw sites. -/
def simdMemoryAccess (first second : Nat) (op : MemOp) (tag : Bool) (s : State) : AccessDescriptor
    :=
  let atDescriptor := simdDescriptorState first second s
  accASIMD0 op false tag (adDraw atDescriptor) atDescriptor.regs

/-- Exact state passed from the SIMD/FP descriptor construction to base selection. -/
def simdMemoryBaseState (first second : Nat) (s : State) : State :=
  let atDescriptor := simdDescriptorState first second s
  skipState (accVectorSites atDescriptor.regs) (bumpState 769 atDescriptor)

theorem simdMemoryBaseState_regs (first second : Nat) (s : State) :
    (simdMemoryBaseState first second s).regs = s.regs := by
  simp only [simdMemoryBaseState, simdDescriptorState, skipState_regs, bump_regs]

theorem simdMemoryBase_noME (first second : Nat) (op : MemOp) (rn : BitVec 5) (tag : Bool)
    (adjust : AccessDescriptor → AccessDescriptor) (k : AccessDescriptor → BitVec 64 → Prog)
        (s : State)
    (spFault : rn.toNat = 31 → spBad (simdMemoryBaseState first second s).regs = true →
      ∃ t, AArch64_SPAlignmentFault () (spCheckState (simdMemoryBaseState first second s)) =
        .error (.User (.Error_ExceptionTaken ())) t)
    (stack : rn.toNat = 31 → spBad (simdMemoryBaseState first second s).regs = false →
      let t := spCheckState (simdMemoryBaseState first second s)
      let p := k (adjust (simdMemoryAccess first second op tag s)) t.regs.SP_EL0
      NoME p.run t ∧ NoSee (p.run t))
    (gpr : rn.toNat ≠ 31 →
      let t := simdMemoryBaseState first second s
      let p := k (adjust (simdMemoryAccess first second op tag s)) (rd64 rn t.regs)
      NoME p.run t ∧ NoSee (p.run t)) :
    NoME (vectorMemoryBaseProg first second op rn tag adjust k).run s ∧
      NoSee ((vectorMemoryBaseProg first second op rn tag adjust k).run s) := by
  apply noME_noSee_of_checked
  simp only [vectorMemoryBaseProg, Prog.run_bump, accASIMDProg_run]
  exact baseProg_checked rn _ (simdMemoryBaseState first second s) spFault
    (fun isSP aligned => checked_of_noME_noSee (stack isSP aligned))
        (fun isGPR => checked_of_noME_noSee (gpr isGPR))


/-- A successful ordinary base selection, including the state after checking SP alignment. -/
def SimdMemoryAddress (rn : BitVec 5) (s : State) (address : BitVec 64) (t : State) : Prop :=
  (rn.toNat = 31 ∧ spBad s.regs = false ∧ t = spCheckState s ∧ address = t.regs.SP_EL0) ∨
    (rn.toNat ≠ 31 ∧ t = s ∧ address = rd64 rn s.regs)

theorem SimdMemoryAddress.regs {rn : BitVec 5} {s t : State} {address : BitVec 64}
    (selected : SimdMemoryAddress rn s address t) : t.regs = s.regs := by
  rcases selected with ⟨_, _, rfl, _⟩ | ⟨_, rfl, _⟩
  · simp only [spCheckState, skipState_regs, bump_regs]
  · rfl

theorem simdUnsignedPrefix_noME (op : MemOp) (rn : BitVec 5)
    (k : AccessDescriptor → BitVec 64 → Prog)
    (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) (fp : FpAccessEdge s)
    (stack : ∀ t, AArch64_CheckFPEnabled () s = .ok () t →
      LoadStackEntry rn (simdMemoryBaseState 4460 4461 t))
    (payload : ∀ t address before, AArch64_CheckFPEnabled () s = .ok () t →
      SimdMemoryAddress rn (simdMemoryBaseState 4460 4461 t) address before →
      let p := k (simdMemoryAccess 4460 4461 op (rn.toNat != 31) t) address
      NoME p.run before ∧ NoSee (p.run before)) :
    NoME (vectorUnsignedPrefix op rn k).run s ∧ NoSee ((vectorUnsignedPrefix op rn k).run s) := by
  unfold vectorUnsignedPrefix vectorImmediatePrefix
  apply fpCheckProgram_noME _ s cfg fp
  intro t enabled
  apply simdMemoryBase_noME 4460 4461 op rn _ id k t (stack t enabled)
  · intro isSP goodSP
    exact payload t _ _ enabled (.inl ⟨isSP, goodSP, rfl, rfl⟩)
  · intro isGPR
    exact payload t _ _ enabled (.inr ⟨isGPR, rfl, rfl⟩)

open IsaWitness.Std.Forms.SimdFpUnsigned

theorem ldrVectorU_noME {real : Type} [SailReal real] (x : Ldr.Fields) (s : State)
    (ready : UserReady Ldr.form s) (off : Debug.Off s)
    (fp : FpAccessEdge (BtiStep.bumpsState [] {s with regs := Register.SEE.set Ldr.form.seeIndex s.regs}))
    (bti : TakenBtiEdge (BtiStep.bumpsState [] {s with regs := Register.SEE.set Ldr.form.seeIndex s.regs}))
    (stack : ∀ t, AArch64_CheckFPEnabled ()
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Ldr.form.seeIndex s.regs}) = .ok
          () t →
      LoadStackEntry x.rn (simdMemoryBaseState 4460 4461 t))
    (payload : ∀ size t address before, transferSize x.high x.size = some size →
      AArch64_CheckFPEnabled ()
        (BtiStep.bumpsState [] {s with regs := Register.SEE.set Ldr.form.seeIndex s.regs}) = .ok
            () t →
      SimdMemoryAddress x.rn (simdMemoryBaseState 4460 4461 t) address before →
      let action := Mem_read (address + offset size x.imm) size.bytes
        (simdMemoryAccess 4460 4461 .MemOp_LOAD (x.rn.toNat != 31) t)
      (∃ v final, action before = .ok v final) ∨
        ∃ final, action before = .error (.User (.Error_ExceptionTaken ())) final) :
    NoME (__DecodeExecute (real := real) .__A64 (Ldr.encode x)) s := by
  refine noME_a64_bti Ldr.decode_eq x s ready off ?_ ((takenBtiEdge_iff _).1 bti)
  let t := BtiStep.bumpsState [] {s with regs := Register.SEE.set Ldr.form.seeIndex s.regs}
  have readyAt : MemStep.MemReady t := MemStep.memReady_decode _ _ (MemStep.memReady_of ready)
  refine outcomes_of_eq (Ldr.program_run x t readyAt) ?_
  unfold Ldr.program
  split
  · exact undefinedProgram_noME t
  · rename_i size hsize
    unfold ldrVectorUProg
    refine simdUnsignedPrefix_noME _ _ _ t (ReadyBtiStep.preparedConfig ready _ _) fp stack ?_
    intro enabledState addr before enabled base
    exact loadVector_noME _ _ _ _ _ (payload size enabledState addr before hsize enabled base)

theorem strVectorU_noME {real : Type} [SailReal real] (x : Str.Fields) (s : State)
    (ready : UserReady Str.form s) (off : Debug.Off s)
    (fp : FpAccessEdge (BtiStep.bumpsState [] {s with regs := Register.SEE.set Str.form.seeIndex s.regs}))
    (bti : TakenBtiEdge (BtiStep.bumpsState [] {s with regs := Register.SEE.set Str.form.seeIndex s.regs}))
    (stack : ∀ t, AArch64_CheckFPEnabled ()
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Str.form.seeIndex s.regs}) = .ok
          () t →
      LoadStackEntry x.rn (simdMemoryBaseState 4460 4461 t))
    (payload : ∀ size t address before, transferSize x.high x.size = some size →
      AArch64_CheckFPEnabled ()
        (BtiStep.bumpsState [] {s with regs := Register.SEE.set Str.form.seeIndex s.regs}) = .ok
            () t →
      SimdMemoryAddress x.rn (simdMemoryBaseState 4460 4461 t) address before →
      let action := Mem_set (address + offset size x.imm) size.bytes
        (simdMemoryAccess 4460 4461 .MemOp_STORE (x.rn.toNat != 31) t)
        (SimdReg.readV (Str.target x.rt) size.bits before.regs)
      (∃ final, action before = .ok () final) ∨
        ∃ final, action before = .error (.User (.Error_ExceptionTaken ())) final) :
    NoME (__DecodeExecute (real := real) .__A64 (Str.encode x)) s := by
  refine noME_a64_bti Str.decode_eq x s ready off ?_ ((takenBtiEdge_iff _).1 bti)
  let t := BtiStep.bumpsState [] {s with regs := Register.SEE.set Str.form.seeIndex s.regs}
  have readyAt : MemStep.MemReady t := MemStep.memReady_decode _ _ (MemStep.memReady_of ready)
  refine outcomes_of_eq (Str.program_run x t readyAt) ?_
  unfold Str.program
  split
  · exact undefinedProgram_noME t
  · rename_i size hsize
    unfold strVectorUProg
    refine simdUnsignedPrefix_noME _ _ _ t (ReadyBtiStep.preparedConfig ready _ _) fp stack ?_
    intro enabledState addr before enabled base
    exact storeVector_noME _ _ _ _ _ (payload size enabledState addr before hsize enabled base)

end IsaWitness.Std.UserView.Decode

end
