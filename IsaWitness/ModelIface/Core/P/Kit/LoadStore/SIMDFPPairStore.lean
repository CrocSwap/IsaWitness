/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.SIMDFPPairStore.Defs
import IsaWitness.ModelIface.Core.P.Kit.LoadStore.SIMDFPPairStore.Defs
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.SIMDFPPair

@[expose] public noncomputable section

/-! SIMD/FP pair stores capture both register values before the first memory operation. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Mem IsaWitness.Std.MemStep IsaWitness.Std.Regime
open IsaWitness.Std.Forms.AddSubShift
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit

theorem vectorPairExit_run (mode : VectorPairAddressing) (rn : BitVec 5) (address : BitVec 64)
    (s : State) (ready : mode.writeback = true → s.regs.PSTATE.EL = 0#2) :
    vectorPairExitModel mode rn address s = (vectorPairExit mode rn address).run s := by
  unfold vectorPairExitModel vectorPairExit
  cases wb : mode.writeback
  · simp only [wb, Bool.false_eq_true, ↓reduceIte, pure_bind]
    exact speSIMDFPTail_run s
  · by_cases sp : rn.toNat = 31
    · simp only [wb, Bool.true_eq, sp, ↓reduceIte, setSP, Prog.run_setRegs]
      refine (bind_okS (IsaWitness.Std.Regs.sp_set_el0 address s (ready wb))).trans ?_
      exact speSIMDFPTail_run _
    · simp only [wb, Bool.true_eq, sp, ↓reduceIte, setX, Prog.run_setRegs]
      refine (bind_okS (IsaWitness.Std.Regs.x_write64_total_spec rn.toNat address s rn.isLt)).trans
          ?_
      rw [speSIMDFPTail_run]
      congr 1
      simp [writeX64, sp]

theorem storeVectorPair_run (size : VectorTransferSize) (rt rt2 : Fin 32) (address : BitVec 64)
    (acc : AccessDescriptor) (model : SailM Unit) (program : Prog) (s : State)
    (tail : ∀ v1 v2 mid out,
      Mem_set (BitVec.addInt address 0) size.bytes acc v1 s = .ok () mid →
      Mem_set (BitVec.addInt address (size.bytes : Int)) size.bytes acc v2 mid = .ok () out →
      model out = program.run out) :
    storeVectorPairModel size rt rt2 address acc model s =
      (storeVectorPair size rt rt2 address acc program).run s := by
  rw [storeVectorPair, Prog.run_peek, Prog.run_peek]
  unfold storeVectorPairModel
  refine (bind_okS (SimdReg.readV_run rt size.bits size.width s)).trans ?_
  refine (bind_okS (SimdReg.readV_run rt2 size.bits size.width s)).trans ?_
  rw [Prog.run_call]
  cases left : Mem_set (BitVec.addInt address 0) size.bytes acc (SimdReg.readV rt size.bits s.regs)
      s with
  | error e mid => simp only [Call.run, Mem.Call.run, Bind.bind, EStateM.bind, left]
  | ok value mid =>
    cases value
    simp only [Call.run, Mem.Call.run, Bind.bind, EStateM.bind, left, Prog.run_call]
    cases right : Mem_set (BitVec.addInt address (size.bytes : Int)) size.bytes acc
        (SimdReg.readV rt2 size.bits s.regs) mid with
    | error e out => simp only [Call.run, Mem.Call.run, right]
    | ok value out =>
      cases value
      simp only [Call.run, Mem.Call.run, right]
      exact tail _ _ mid out left right

theorem strVectorPair_lower (mode : VectorPairAddressing) (size : VectorPairSize) (rn : BitVec 5)
    (rt rt2 : Fin 32)
    (offset : BitVec 64) (s : State) (ready : MemReady s)
    (keeps : mode.writeback = true → ∀ va acc v t out,
      Mem_set va size.transfer.bytes acc v t = .ok () out → t.regs.PSTATE.EL = 0#2 →
          out.regs.PSTATE.EL = 0#2) :
    strVectorPairModel mode size rn rt rt2 offset s = (strVectorPairProg mode size rn rt rt2
        offset).run s := by
  unfold strVectorPairModel strVectorPairProg
  refine pairPrefix_run mode size .MemOp_STORE rn _ _ s ready (fun acc base t same => ?_)
  apply storeVectorPair_run
  intro v1 v2 mid out left right
  apply vectorPairExit_run
  intro wb
  have el0 : t.regs.PSTATE.EL = 0#2 := by rw [same, ready.el0]
  exact keeps wb _ _ _ _ _ right (keeps wb _ _ _ _ _ left el0)

theorem strVectorPair_exact (mode : VectorPairAddressing) (size : VectorPairSize) (rn : BitVec 5)
    (rt rt2 : Fin 32) (offset : BitVec 64) :
    frozenVectorPair mode size .MemOp_STORE rn rt rt2 offset false =
      strVectorPairModel mode size rn rt rt2 offset := by
  cases mode <;> cases size <;>
    simp (config := {decide := true}) only [frozenVectorPair, strVectorPairModel, pairPrefixModel,
      vectorPairExitModel, storeVectorPairModel, vectorBaseModel, discardVectorDraws,
      execute_aarch64_instrs_memory_pair_simdfp_no_alloc,
          execute_aarch64_instrs_memory_pair_simdfp_post_idx,
      VectorPairAddressing.nonTemp, VectorPairAddressing.postIndex, VectorPairAddressing.writeback,
      VectorPairAddressing.accessAddress, VectorPairAddressing.draws, VectorPairAddressing.sites,
      VectorPairSize.transfer, VectorTransferSize.bytes, VectorTransferSize.scale,
          VectorTransferSize.bits,
      List.zip, List.zipWith, Nat.reducePow, Nat.reduceMul, beq_iff_eq, map_eq_pure_bind,
          bind_assoc, pure_bind,
      ArmFull.assert, PreSail.assert, Sail.BitVec.castWidth_eq, Bool.not_false, Bool.false_eq_true,
      Bool.true_eq, Bool.true_or, Bool.false_or, ↓reduceIte] <;> rfl


end IsaWitness.Std.LdstKit
