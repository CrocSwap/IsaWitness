/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.LoadStore.SIMDFPLiteral.Defs
import all IsaWitness.Std.Kit.LoadStore.SIMDFPLiteral.Defs
public import IsaWitness.Std.Kit.LoadStore.SIMDFPLoad
public import IsaWitness.Std.Kit.LoadStore.SIMDFPReads
public import IsaWitness.Std.Kit.LoadStore.SIMDFPEffects
public import IsaWitness.Std.Kit.LoadStore.SIMDFPPair

public section

/-! Exact PC-relative SIMD/FP loads. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Mem IsaWitness.Std.MemStep IsaWitness.Std.SimdAccess IsaWitness.Std.Regime IsaWitness.Std.UserView
open IsaWitness.Std.Forms.ScalarFP (ProgramEffects)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit

private theorem literal_exact (size : VectorPairSize) (rt : Fin 32) (offset : BitVec 64) :
    execute_aarch64_instrs_memory_literal_simdfp false offset size.transfer.bytes rt.val false =
      vectorLiteralModel size rt offset := by
  cases size <;>
    simp only [execute_aarch64_instrs_memory_literal_simdfp, vectorLiteralModel, loadVectorModel, VectorPairSize.transfer,
      VectorTransferSize.bits, VectorTransferSize.bytes, VectorTransferSize.scale, map_eq_pure_bind, bind_assoc,
      pure_bind, Sail.BitVec.castWidth_eq, Nat.reducePow, Nat.reduceMul] <;> rfl

theorem vectorLiteral_run (size : VectorPairSize) (rt : Fin 32) (offset : BitVec 64) (s : State) (ready : MemReady s) :
    execute_aarch64_instrs_memory_literal_simdfp false offset size.transfer.bytes rt.val false s =
      (vectorLiteralProg size rt offset).run s := by
  rw [literal_exact, vectorLiteralProg, Prog.run_peek,
    ← checkFpen_run _ s ready.el0 ready.noAArch32Above ready.aa64el0]
  unfold vectorLiteralModel PC_read CheckFPEnabled64
  cases h : AArch64_CheckFPEnabled () s with
  | error err t => simp only [Bind.bind, EStateM.bind, PreSail.readReg_apply, h]
  | ok success t =>
    cases success
    have same := checkFPEnabled_regs s t ready.el0 ready.noAArch32Above ready.aa64el0 h
    have ht : MemReady t := by
      constructor <;> rw [same]
      · exact ready.el0
      · exact ready.nRW
      · exact ready.noAArch32Above
      · exact ready.aa64el0
      · exact ready.securityEncoding
      · exact ready.implementationParameters
    have desc := createAccDescASIMD_run .MemOp_LOAD false false t ht
    simp only [Bind.bind, EStateM.bind, PreSail.readReg_apply, h, desc, accASIMDProg_run]
    let out := skipState (accVectorSites t.regs) (bumpState 769 t)
    have hout : ReadyBtiStep.ExecutionConfig out.regs := by
      have sameOut : out.regs = s.regs := by simp only [out, skipState_regs, bump_regs, same]
      rw [sameOut]
      exact ⟨ready.el0, ready.nRW, ready.aa64el0, ready.noAArch32Above, ready.implementationParameters⟩
    apply loadVector_runWith
    intro v after hread
    exact read_ok_execConfig (.mem (.read (s.regs._PC + offset) size.transfer.bytes
      (accASIMD0 .MemOp_LOAD false false (adDraw t) t.regs))) (Or.inl rfl) out v after hread hout

theorem vectorLiteral_reads (size : VectorPairSize) (rt : Fin 32) (offset : BitVec 64) :
    (vectorLiteralProg size rt offset).Reads vectorMemoryReads :=
  .peek (fun _ _ h => by rw [agree_PC h (vector_bti _ (by decide))]) (fun addr =>
    checkFpen_reads vector_access (vector_descriptor_reads _ _ _ _ fun acc =>
      loadVector_reads size.transfer rt addr acc))

theorem vectorLiteral_effects (size : VectorPairSize) (rt : Fin 32) (offset : BitVec 64) :
    VectorEffects true (vectorLiteralProg size rt offset) := by
  refine .peek (fun addr => ProgramEffects.checkFpen (by decide) (.choose (by decide) fun seed => ?_))
  have peek := ProgramEffects.peek (read := accASIMD0 .MemOp_LOAD false false seed) (fun acc =>
    loadVector_effects size.transfer rt addr acc)
  exact ⟨.skip peek.writes, .skip peek.calls, .skip peek.choices⟩


end IsaWitness.Std.LdstKit
