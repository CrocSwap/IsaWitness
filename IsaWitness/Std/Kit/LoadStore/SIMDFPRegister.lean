/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.AddSubExtend.Extend
public import IsaWitness.Std.Kit.AddSubShift.Core.Lemmas
public import IsaWitness.Std.Kit.LoadStore.SIMDFPRegister.Defs
import all IsaWitness.Std.Kit.LoadStore.SIMDFPRegister.Defs
public import IsaWitness.Std.Kit.AddSubExtend.Extend.Defs
public import IsaWitness.Std.Kit.LoadStore.SIMDFPReads
public import IsaWitness.Std.Kit.LoadStore.SIMDFPEffects

public section

/-! Register-offset SIMD/FP transfers use the frozen ExtendReg before checking FP access. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Mem IsaWitness.Std.MemStep IsaWitness.Std.SimdAccess IsaWitness.Std.UserView IsaWitness.Std.Regime
open IsaWitness.Std.Forms.AddSubShift (rd64 rd64_agree readsList)
open IsaWitness.Std.Forms.ScalarFP (ProgramEffects)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit

theorem registerShift_bound (size : VectorTransferSize) (scaled : Bool) : registerShift size scaled ≤ 4 := by
  cases scaled <;> cases size <;> decide

private theorem registerVector_exact (size : VectorTransferSize) (load : Bool) (rn rm : BitVec 5) (rt : Fin 32)
    (ext : ExtendType) (scaled : Bool) :
    execute_aarch64_instrs_memory_single_simdfp_register size.bits ext rm.toNat (registerMemOp load) rn.toNat
      false false (registerShift size scaled) rt.val true false = registerVectorModel size load rn rm rt ext scaled := by
  cases load <;> cases size <;>
    simp (config := {decide := true}) only [execute_aarch64_instrs_memory_single_simdfp_register, registerMemOp,
      registerVectorModel, vectorImmediatePrefixModel, vectorMemoryBaseModel, createAccDescASIMD_eq, id, vectorBaseModel, loadVectorModel,
      VectorTransferSize.bits, VectorTransferSize.bytes, VectorTransferSize.scale, Nat.reducePow, Nat.reduceMul,
      map_eq_pure_bind, bind_assoc, pure_bind, bind_pure, Sail.BitVec.castWidth_eq, beq_iff_eq,
      ArmFull.assert, PreSail.assert, Bool.true_eq, Bool.false_eq_true, Bool.not_false, ↓reduceIte] <;> rfl

theorem registerVector_run (size : VectorTransferSize) (load : Bool) (rn rm : BitVec 5) (rt : Fin 32)
    (ext : ExtendType) (scaled : Bool) (s : State) (ready : MemReady s) :
    execute_aarch64_instrs_memory_single_simdfp_register size.bits ext rm.toNat (registerMemOp load) rn.toNat
      false false (registerShift size scaled) rt.val true false s = (registerVectorProg size load rn rm rt ext scaled).run s := by
  rw [registerVector_exact, registerVectorProg, Prog.run_peek, BtiStep.run_bumps]
  unfold registerVectorModel
  have read : X_read rm.toNat 64 s = .ok (rd64 rm s.regs) s :=
    IsaWitness.Std.Regs.x_read64_total_spec _ s rm.isLt
  have extend := Forms.AddSubExtend.extendReg_run 64 ext (registerShift size scaled) rm _ s (by decide)
    (registerShift_bound size scaled) read
  rw [bind_okS extend]
  let t := BtiStep.bumpsState Forms.AddSubExtend.extendSites s
  have same : t.regs = s.regs := BtiStep.bumpsState_regs _ _
  have rtReady : MemReady t := by
    constructor <;> rw [same]
    · exact ready.el0
    · exact ready.nRW
    · exact ready.noAArch32Above
    · exact ready.aa64el0
    · exact ready.securityEncoding
    · exact ready.implementationParameters
  apply vectorImmediatePrefix_run size _ _ _ _ _ _ _ t rtReady
  intro acc base u agree
  cases load with
  | false => exact storeVector_run size rt _ acc u
  | true =>
    apply loadVector_runWith
    intro v out h
    have cfg : ReadyBtiStep.ExecutionConfig u.regs := by
      rw [agree, same]
      exact ⟨ready.el0, ready.nRW, ready.aa64el0, ready.noAArch32Above, ready.implementationParameters⟩
    exact read_ok_execConfig (.mem (.read (base + Forms.AddSubExtend.regValue ext
      (registerShift size scaled) (rd64 rm s.regs)) size.bytes acc)) (Or.inl rfl) u v out h cfg

theorem registerVector_reads (size : VectorTransferSize) (load : Bool) (rn rm : BitVec 5) (rt : Fin 32)
    (ext : ExtendType) (scaled : Bool) : (registerVectorProg size load rn rm rt ext scaled).Reads vectorMemoryReads := by
  apply Prog.Reads.peek
  · intro r r' agree
    rw [rd64_agree rm]
    intro l hl
    exact agree l (by simp [vectorMemoryReads, hl])
  · intro offset
    apply BtiStep.bumps_reads
    refine checkFpen_reads vector_access (.bump (.bump (vector_descriptor_reads _ _ _ _ ?_)))
    intro acc
    apply vectorBase_reads
    intro base
    cases load
    · exact storeVector_reads size rt (base + offset) acc
    · exact loadVector_reads size rt (base + offset) acc

theorem registerVector_effects (size : VectorTransferSize) (load : Bool) (rn rm : BitVec 5) (rt : Fin 32)
    (ext : ExtendType) (scaled : Bool) : VectorEffects load (registerVectorProg size load rn rm rt ext scaled) := by
  have fp : CallKind.fpAccessTrap ∈ vectorCalls load := by cases load <;> decide
  have sp : CallKind.spAlignmentFault ∈ vectorCalls load := by cases load <;> decide
  have draw : 769 ∈ vectorChoices load := by cases load <;> decide
  unfold registerVectorProg vectorImmediatePrefix vectorMemoryBaseProg accASIMDProg
  refine .peek (fun offset => ProgramEffects.bumps _ <|
    ProgramEffects.checkFpen fp (.bump (.bump (.choose draw (fun seed => ?_)))))
  have body (acc : AccessDescriptor) : VectorEffects load (baseProg rn fun base =>
      if load then loadVector size rt (base + offset) acc else storeVector size rt (base + offset) acc) := by
    apply vectorBase_effects sp
    intro base
    cases load
    · exact storeVector_effects size rt (base + offset) acc
    · exact loadVector_effects size rt (base + offset) acc
  have read := ProgramEffects.peek (read := accASIMD0 (registerMemOp load) false true seed) body
  exact ⟨.skip read.writes, .skip read.calls, .skip read.choices⟩


end IsaWitness.Std.LdstKit
