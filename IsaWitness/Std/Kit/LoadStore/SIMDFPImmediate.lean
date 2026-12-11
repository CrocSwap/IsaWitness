/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.LoadStore.SIMDFPImmediate.Defs
import all IsaWitness.Std.Kit.LoadStore.SIMDFPImmediate.Defs
public import IsaWitness.Std.Kit.LoadStore.SIMDFPPairStore
public import IsaWitness.Std.Kit.LoadStore.SIMDFPPairFrames
public import IsaWitness.Std.Kit.LoadStore.SIMDFPVectorWriteFrame

@[expose] public section

/-! Signed-immediate SIMD/FP addressing, transfer and writeback. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Mem IsaWitness.Std.MemStep IsaWitness.Std.UserView
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit

theorem storeVectorThen_run (size : VectorTransferSize) (rt : Fin 32) (address : BitVec 64)
    (acc : AccessDescriptor) (s : State) (m : SailM Unit) (k : Prog)
    (tail : ∀ t, Mem_set address size.bytes acc (SimdReg.readV rt size.bits s.regs) s = .ok () t →
      m t = k.run t) :
    storeVectorThenModel size rt address acc m s = (storeVectorThen size rt address acc k).run s := by
  simp only [storeVectorThenModel, storeVectorThen, Prog.run_peek, Prog.run_call, Call.run, Mem.Call.run,
    Bind.bind, EStateM.bind, SimdReg.readV_run rt size.bits size.width s]
  cases written : Mem_set address size.bytes acc (SimdReg.readV rt size.bits s.regs) s with
  | error e t => simp only [written]
  | ok v t =>
    cases v
    simpa only [written] using tail t written

theorem loadVectorThen_run (size : VectorTransferSize) (rt : Fin 32) (address : BitVec 64)
    (acc : AccessDescriptor) (s : State) (ready : ReadyBtiStep.ExecutionConfig s.regs)
    (m : SailM Unit) (k : Prog) (tail : ∀ t, ReadyBtiStep.ExecutionConfig t.regs → m t = k.run t) :
    loadVectorThenModel size rt address acc m s = (loadVectorThen size rt address acc k).run s := by
  rw [loadVectorThen, Prog.run_call]
  unfold loadVectorThenModel
  cases read : Mem_read address size.bytes acc s with
  | error err t => simp only [Call.run, Mem.Call.run, Bind.bind, EStateM.bind, read]
  | ok v t =>
    have kept := read_ok_execConfig (.mem (.read address size.bytes acc)) (Or.inl rfl) s v t read ready
    simp only [Call.run, Mem.Call.run, Bind.bind, EStateM.bind, read, Prog.thenProg_run]
    rw [← SimdReg.writeV_run rt size.width (fun _ => v) t kept]
    cases write : V_set rt.val size.bits v t with
    | error err out => simp only [write]
    | ok done out =>
      cases done
      simpa only [write] using tail out (vectorSet_ok_execConfig rt.val size.bits v t out write kept)

theorem signedVector_lower (mode : VectorImmediateMode) (size : VectorTransferSize) (load : Bool)
    (rn : BitVec 5) (rt : Fin 32) (offset : BitVec 64) (s : State) (ready : MemReady s) :
    signedVectorModel mode size load rn rt offset s = (signedVectorProg mode size load rn rt offset).run s := by
  apply vectorImmediatePrefix_run size _ _ _ _ _ _ _ s ready
  intro acc base t same
  cases load with
  | false =>
    apply storeVectorThen_run
    intro out h
    exact vectorPairExit_run mode.addressing rn (base + offset) out (fun _ =>
      store_ok_el0 _ _ _ _ t out h (same ▸ ready.el0))
  | true =>
    apply loadVectorThen_run
    · rw [same]
      exact ⟨ready.el0, ready.nRW, ready.aa64el0, ready.noAArch32Above, ready.implementationParameters⟩
    · exact fun u r => vectorPairExit_run mode.addressing rn (base + offset) u (fun _ => r.el0)

private theorem frozenSignedVector_eq (mode : VectorImmediateMode) (size : VectorTransferSize) (load : Bool)
    (rn : BitVec 5) (rt : Fin 32) (offset : BitVec 64) :
    frozenSignedVector mode size load rn rt offset = signedVectorModel mode size load rn rt offset := by
  cases mode <;> cases load <;> cases size <;>
    simp (config := {decide := true}) only [frozenSignedVector, signedVectorModel, vectorImmediatePrefixModel, vectorMemoryBaseModel, createAccDescASIMD_eq, id,
      vectorBaseModel, vectorPairExitModel, loadVectorThenModel, storeVectorThenModel,
      VectorImmediateMode.addressing, VectorImmediateMode.first, VectorImmediateMode.second,
      VectorPairAddressing.postIndex, VectorPairAddressing.writeback, VectorPairAddressing.accessAddress,
      execute_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_normal,
      execute_aarch64_instrs_memory_single_simdfp_immediate_signed_post_idx,
      VectorTransferSize.bits, VectorTransferSize.bytes, VectorTransferSize.scale,
      ArmFull.assert, PreSail.assert, map_eq_pure_bind, bind_assoc, pure_bind, bind_pure,
      Sail.BitVec.castWidth_eq, Nat.reducePow, Nat.reduceMul, beq_iff_eq,
      Bool.true_eq, Bool.false_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte] <;> rfl

theorem signedVector_run (mode : VectorImmediateMode) (size : VectorTransferSize) (load : Bool)
    (rn : BitVec 5) (rt : Fin 32) (offset : BitVec 64) (s : State) (ready : MemReady s) :
    frozenSignedVector mode size load rn rt offset s = (signedVectorProg mode size load rn rt offset).run s := by
  rw [frozenSignedVector_eq]
  exact signedVector_lower mode size load rn rt offset s ready


end IsaWitness.Std.LdstKit
