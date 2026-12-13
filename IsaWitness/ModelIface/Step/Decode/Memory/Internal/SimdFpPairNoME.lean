/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.SimdFpMemoryNoME

public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Draw
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.SimdFpSignedNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.SimdFpMemoryNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LdrNoME
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.VectorResultNoME
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.Outcome
public import IsaWitness.ModelIface.Step.Interface.Ready

public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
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
    obtain ⟨w, second⟩ := undef_pure (.bits size.bits) trivial (nextLabel 6 (bumpState 6 s)) (bumpState 6 (bumpState 6 s))
    simp only [pairUnknown, ite_true, Prog.run_choose, first, second]
    exact finish v w _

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

theorem vectorPairBaseState_regs (mode : VectorPairAddressing) (s : State) :
    (vectorPairBaseState mode s).regs = s.regs := by
  simp only [vectorPairBaseState, vectorPairDescriptorState, skipState_regs, bump_regs, BtiStep.bumpsState_regs]

private theorem simdPairPrefix_noME (mode : VectorPairAddressing) (op : MemOp) (rn : BitVec 5)
    (k : AccessDescriptor → BitVec 64 → Prog) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (fp : FpAccessEdge s)
    (stack : ∀ t, AArch64_CheckFPEnabled () s = .ok () t → LoadStackEntry rn (vectorPairBaseState mode t))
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
    (stack : ∀ t, AArch64_CheckFPEnabled () s = .ok () t → LoadStackEntry rn (vectorPairBaseState mode t))
    (memory : ∀ t address before, AArch64_CheckFPEnabled () s = .ok () t →
      SimdMemoryAddress rn (vectorPairBaseState mode t) address before →
      SimdPairReadOutcomes size.transfer (mode.accessAddress address offset) (vectorPairAccess mode .MemOp_LOAD rn t) before) :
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
    (stack : ∀ t, AArch64_CheckFPEnabled () s = .ok () t → LoadStackEntry rn (vectorPairBaseState mode t))
    (memory : ∀ t address before, AArch64_CheckFPEnabled () s = .ok () t →
      SimdMemoryAddress rn (vectorPairBaseState mode t) address before →
      SimdPairStoreOutcomes size.transfer rt rt2 (mode.accessAddress address offset) (vectorPairAccess mode .MemOp_STORE rn t) before) :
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

/-- The execute program after selecting a SIMD/FP pair store width. -/
def vectorPairStoreProgram (mode : VectorPairAddressing) (rn rt rt2 : BitVec 5)
    (imm : BitVec 7) (opc : BitVec 2) : Prog :=
  match pairSize opc with
  | none => .raise (fun _ => .Error_Undefined ())
  | some size => strVectorPairProg mode size rn (pairRegister rt) (pairRegister rt2) (pairOffset size imm)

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
      SimdPairStoreOutcomes size.transfer (pairRegister rt) (pairRegister rt2) (mode.accessAddress address (pairOffset size imm))
        (vectorPairAccess mode .MemOp_STORE rn t) before) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine noME_a64_bti dispatch x s ready off ?_ ((takenBtiEdge_iff _).1 bti)
  let decoded := loadDecodeState form [] s
  refine outcomes_of_eq (programRun decoded (MemStep.memReady_decode _ _ (MemStep.memReady_of ready))) ?_
  unfold vectorPairStoreProgram
  cases width : pairSize opc with
  | none => exact undefinedProgram_noME decoded
  | some size =>
    exact strVectorPair_noME mode size rn (pairRegister rt) (pairRegister rt2) _ decoded
      (ReadyBtiStep.preparedConfig ready _ _) fp stack
      (fun t a before enabled base => memory size t a before width enabled base)

end IsaWitness.Std.UserView.Decode

end
