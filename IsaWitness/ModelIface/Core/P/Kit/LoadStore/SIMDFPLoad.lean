/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
import IsaWitness.ModelIface.Core.P.Kit.Memory.Internal.AccDescASIMD
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.SIMDFPLoad.Defs
import IsaWitness.ModelIface.Core.P.Kit.LoadStore.SIMDFPLoad.Defs
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.SIMDFP
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.Sequence
public import IsaWitness.ModelIface.Core.P.Kit.UserView.ReadOk

public noncomputable section

/-! Vector load, its exact V_set writeback, and the post-write statistical profile sample. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Mem IsaWitness.Std.MemStep
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit

theorem loadVector_runWith (size : VectorTransferSize) (rt : Fin 32) (address : BitVec 64)
    (acc : AccessDescriptor) (s : State)
    (keeps : ∀ value t, Mem_read address size.bytes acc s = .ok value t →
      ReadyBtiStep.ExecutionConfig t.regs) :
    loadVectorModel size rt address acc s = (loadVector size rt address acc).run s := by
  rw [loadVector, loadVectorThen, Prog.run_call]
  unfold loadVectorModel
  cases read : Mem_read address size.bytes acc s with
  | error e t => simp only [Call.run, Mem.Call.run, Bind.bind, EStateM.bind, read]
  | ok value t =>
    simp only [Call.run, Mem.Call.run, Bind.bind, EStateM.bind, read, Prog.thenProg_run]
    have write := SimdReg.writeV_run rt size.width (fun _ => value) t (keeps value t read)
    rw [← write]
    cases written : V_set rt.val size.bits value t with
    | error e out => simp only [written]
    | ok done out =>
      cases done
      simp only [written]
      exact speSIMDFPTail_run out

theorem ldrVectorU_runWith (size : VectorTransferSize) (rn : BitVec 5) (rt : Fin 32) (offset :
    BitVec 64)
    (s : State) (ready : MemReady s)
    (keeps : ∀ addr acc t value out, t.regs = s.regs →
      Mem_read addr size.bytes acc t = .ok value out → ReadyBtiStep.ExecutionConfig out.regs) :
    execute_aarch64_instrs_memory_single_simdfp_immediate_signed_post_idx size.bits .MemOp_LOAD
      rn.toNat false offset false rt.val (rn.toNat != 31) false s =
      (ldrVectorUProg size rn rt offset).run s := by
  rw [ldrVectorUProg, ← vectorUnsignedPrefix_runWith size .MemOp_LOAD rn
    (fun acc base => loadVectorModel size rt (base + offset) acc) _ s ready
    (fun acc base t agree => loadVector_runWith size rt (base + offset) acc t (fun value out h =>
      keeps _ _ t value out agree h))]
  cases size <;>
    simp (config := {decide := true}) only [vectorUnsignedPrefixModel, vectorImmediatePrefixModel,
        vectorMemoryBaseModel, createAccDescASIMD_eq, id, loadVectorModel,
      execute_aarch64_instrs_memory_single_simdfp_immediate_signed_post_idx,
      VectorTransferSize.bits, VectorTransferSize.bytes, VectorTransferSize.scale, Nat.reducePow,
      Nat.reduceMul, vectorBaseModel, beq_iff_eq, bind_assoc, pure_bind, map_eq_pure_bind,
      ArmFull.assert, PreSail.assert, Sail.BitVec.castWidth_eq, Bool.not_false, Bool.false_eq_true,
      ↓reduceIte] <;> rfl

theorem ldrVectorU_run (size : VectorTransferSize) (rn : BitVec 5) (rt : Fin 32) (offset : BitVec
    64)
    (s : State) (ready : MemReady s) :
    execute_aarch64_instrs_memory_single_simdfp_immediate_signed_post_idx size.bits .MemOp_LOAD
      rn.toNat false offset false rt.val (rn.toNat != 31) false s =
      (ldrVectorUProg size rn rt offset).run s := by
  have cfg : ReadyBtiStep.ExecutionConfig s.regs :=
    ⟨ready.el0, ready.nRW, ready.aa64el0, ready.noAArch32Above, ready.implementationParameters⟩
  apply ldrVectorU_runWith size rn rt offset s ready
  intro addr acc t value out agree read
  exact UserView.read_ok_execConfig (.mem (.read addr size.bytes acc)) (Or.inl rfl) t value out read
    (agree.symm ▸ cfg)


end IsaWitness.Std.LdstKit
