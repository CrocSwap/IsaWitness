/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.SimdFpMemoryNoME

public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.SimdFpMemoryNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LdrNoME
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.VectorResultNoME
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.Outcome
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.UserView IsaWitness.Std.SimdAccess
open IsaWitness.Std.Forms.SimdFpImmediate IsaWitness.Std.Regime
open IsaWitness.Std.Forms.SimdFpUnsigned (transferSize)

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false

theorem vectorPairExit_returns (mode : VectorPairAddressing) (rn : BitVec 5) (address : BitVec 64)
    (s : State) : ∃ t, (vectorPairExit mode rn address).run s = .ok () t := by
  unfold vectorPairExit
  split
  · split
    · simpa only [setSP, Prog.run_setRegs] using simdSpeTail_returns _
    · simpa only [setX, Prog.run_setRegs] using simdSpeTail_returns _
  · exact simdSpeTail_returns s

theorem signedVectorLoad_noME (size : VectorTransferSize) (rt : Fin 32) (va : BitVec 64)
    (acc : AccessDescriptor) (tail : Prog) (s : State)
    (finish : ∀ t, ∃ u, tail.run t = .ok () u)
    (memory : (∃ value t, Mem_read va size.bytes acc s = .ok value t) ∨
      ∃ t, Mem_read va size.bytes acc s = .error (.User (.Error_ExceptionTaken ())) t) :
    NoME (loadVectorThen size rt va acc tail).run s ∧ NoSee
        ((loadVectorThen size rt va acc tail).run s) :=
      by
  apply noME_noSee_of_checked
  simp only [loadVectorThen, Prog.run_call, Call.run, Mem.Call.run]
  rcases memory with ⟨value, t, completed⟩ | ⟨t, fault⟩
  · obtain ⟨u, written⟩ := vectorWriter_returns rt (fun _ => value) t
    obtain ⟨final, done⟩ := finish u
    exact checkedOfOk (value := ()) (state := final) (by
      simp only [completed, Prog.thenProg_run]
      exact (bind_okS written).trans done)
  · exact checkedOfTaken (state := t) (by simp only [fault])

theorem signedVectorStore_noME (size : VectorTransferSize) (rt : Fin 32) (va : BitVec 64)
    (acc : AccessDescriptor) (tail : Prog) (s : State)
    (finish : ∀ t, ∃ u, tail.run t = .ok () u)
    (memory : (∃ t, Mem_set va size.bytes acc (SimdReg.readV rt size.bits s.regs) s = .ok () t) ∨
      ∃ t, Mem_set va size.bytes acc (SimdReg.readV rt size.bits s.regs) s =
        .error (.User (.Error_ExceptionTaken ())) t) :
    NoME (storeVectorThen size rt va acc tail).run s ∧ NoSee
        ((storeVectorThen size rt va acc tail).run s) :=
      by
  apply noME_noSee_of_checked
  simp only [storeVectorThen, Prog.run_peek, Prog.run_call, Call.run, Mem.Call.run]
  rcases memory with ⟨t, completed⟩ | ⟨t, fault⟩
  · obtain ⟨final, done⟩ := finish t
    exact checkedOfOk (value := ()) (state := final) (by simp only [completed, done])
  · exact checkedOfTaken (state := t) (by simp only [fault])

/-- The exact memory action for the signed SIMD/FP load or store with the selected base. -/
def signedSimdMemory (mode : VectorImmediateMode) (load : Bool) (size : VectorTransferSize)
    (rn rt : BitVec 5) (offset address : BitVec 64) (enabled before : State) : Prop :=
  let va := mode.addressing.accessAddress address offset
  let acc := simdMemoryAccess mode.first mode.second (if load then .MemOp_LOAD else .MemOp_STORE)
      (mode.tag rn) enabled
  if load then
    (∃ value final, Mem_read va size.bytes acc before = .ok value final) ∨
      ∃ final, Mem_read va size.bytes acc before = .error (.User (.Error_ExceptionTaken ())) final
  else
    let action := Mem_set va size.bytes acc (SimdReg.readV (target rt) size.bits before.regs)
    (∃ final, action before = .ok () final) ∨
      ∃ final, action before = .error (.User (.Error_ExceptionTaken ())) final

theorem signedVector_decode_noME {F real : Type} [SailReal real] {form : Form}
    {encode : F → BitVec 32}
    (mode : VectorImmediateMode) (load : Bool) (rn rt : BitVec 5) (imm : BitVec 9)
    (size : Option VectorTransferSize) (x : F) (s : State) (ready : UserReady form s)
        (off : Debug.Off s)
    (dispatch : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => immediateModel mode load rt rn imm size)
        (loadDecodeState form [] s))
    (fp : FpAccessEdge (loadDecodeState form [] s)) (bti : TakenBtiEdge (loadDecodeState form [] s))
    (stack : ∀ t, AArch64_CheckFPEnabled () (loadDecodeState form [] s) = .ok () t →
      LoadStackEntry rn (simdMemoryBaseState mode.first mode.second t))
    (memory : ∀ w t address before, size = some w →
      AArch64_CheckFPEnabled () (loadDecodeState form [] s) = .ok () t →
      SimdMemoryAddress rn (simdMemoryBaseState mode.first mode.second t) address before →
      signedSimdMemory mode load w rn rt (sign_extend imm 64) address t before) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine noME_a64_bti_at (body := fun _ => immediateModel mode load rt rn imm size)
    (sites := []) x s ready off dispatch ?_ ((takenBtiEdge_iff _).1 bti)
  let decoded := loadDecodeState form [] s
  refine outcomes_of_eq (immediate_run mode load rt rn imm size decoded
    (MemStep.memReady_decode _ _ (MemStep.memReady_of ready))) ?_
  cases hw : size with
  | none => exact undefinedProgram_noME decoded
  | some w =>
    simp only [immediateProg]
    unfold signedVectorProg vectorImmediatePrefix
    apply fpCheckProgram_noME _ decoded (ReadyBtiStep.preparedConfig ready _ _) fp
    intro t enabled
    have payload (addr : BitVec 64) (before : State)
        (selected : SimdMemoryAddress rn (simdMemoryBaseState mode.first mode.second t) addr before)
            :
        let acc := simdMemoryAccess mode.first mode.second
          (if load then .MemOp_LOAD else .MemOp_STORE) (mode.tag rn) t
        let transfer := mode.addressing.accessAddress addr (sign_extend imm 64)
        let tail := vectorPairExit mode.addressing rn (addr + sign_extend imm 64)
        let p := if load then loadVectorThen w (target rt) transfer acc tail
          else storeVectorThen w (target rt) transfer acc tail
        NoME p.run before ∧ NoSee (p.run before) := by
      have mem := memory w t addr before hw enabled selected
      cases load
      · exact signedVectorStore_noME _ _ _ _ _ _ (vectorPairExit_returns _ _ _) mem
      · exact signedVectorLoad_noME _ _ _ _ _ _ (vectorPairExit_returns _ _ _) mem
    apply simdMemoryBase_noME mode.first mode.second _ rn _ id _ t (stack t enabled)
    · intro sp good
      exact payload _ _ (.inl ⟨sp, good, rfl, rfl⟩)
    · intro gpr
      exact payload _ _ (.inr ⟨gpr, rfl, rfl⟩)

end IsaWitness.Std.UserView.Decode

end
