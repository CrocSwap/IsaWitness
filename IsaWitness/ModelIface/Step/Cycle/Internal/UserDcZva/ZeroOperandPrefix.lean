/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.UserDcZva.ZeroOperandKit

/-! # D378/A26/D1046: the DC ZVA operand is `X[Rt]` (`ZeroOperandPrefix` + `ZeroOpsPrefix`) -/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Regime
open IsaWitness.Std.Forms.AddSubShift (rd64)

namespace IsaWitness.Std.Leak
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [IsaWitness.ModelIface.Step.StepFacts]

/-- Close a `ZROVAt s m` subgoal in linear DFS time. -/
local macro "zrov_tac" h32:ident h64:ident : tactic => `(tactic| (
  repeat (
    first
    | exact zrov_pure _ _
    | exact zrov_readReg _ _
    | exact zrov_feature _ _
    | exact zrov_haveEL _ _
    | exact zrov_el2Enabled $h32 $h64
    | with_reducible apply zrov_bind_assoc
    | with_reducible apply zrov_bind_pure
    | with_reducible apply zrov_bind_ite
    | with_reducible apply zrov_bind
    | apply zrov_ite
    | (with_reducible intro _)
  )
))

/-- **The DC ZVA operand is `X[Rt]`** (every returning EL0 run of `DC_ZVA_SysOpsWrite`
reaches `AArch64_MemZero (rd64 x s.regs) .CacheType_Data` after a read-only prefix). -/
theorem zeroOpsPrefix_operand (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4)
    (op2 : BitVec 3) (crm : BitVec 4) (x : BitVec 5) (s t : State)
    (hel0 : s.regs.PSTATE.EL = EL0)
    (h32 : noAArch32Above s.regs)
    (h64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (h : DC_ZVA_SysOpsWrite_4df78ae16ed9b1bc el op0 op1 crn op2 crm x.toNat s = .ok () t) :
    ∃ u, u.regs = s.regs ∧ u.mem = s.mem ∧ u.events = s.events ∧ u.tags = s.tags ∧
      AArch64_MemZero (rd64 x s.regs) .CacheType_Data u = .ok () t := by
  have hTo : ToZeroVAt x s
      (DC_ZVA_SysOpsWrite_4df78ae16ed9b1bc el op0 op1 crn op2 crm x.toNat) := by
    unfold DC_ZVA_SysOpsWrite_4df78ae16ed9b1bc
    repeat (with_reducible apply toZeroV_bind_readReg)
    apply toZeroV_ite_true (by change (s.regs.PSTATE.EL == EL0) = true; rw [hel0]; rfl)
    -- Guard 1 (w__11): EL1/EL2 trap
    refine toZeroV_bind_zrov (by zrov_tac h32 h64) fun _ =>
      toZeroV_ite _ (fun _ => ?_) (fun _ => ?_)
    · refine toZeroV_bind_zrov (by zrov_tac h32 h64) fun _ =>
        toZeroV_ite _ (fun _ => toZeroV_trap _ _) (fun _ => toZeroV_trap _ _)
    -- Guard 2 (w__18): EL2 trap
    refine toZeroV_bind_zrov (by zrov_tac h32 h64) fun _ =>
      toZeroV_ite _ (fun _ => toZeroV_trap _ _) (fun _ => ?_)
    -- Guard 3 (w__28): EL2 trap
    refine toZeroV_bind_zrov (by zrov_tac h32 h64) fun _ =>
      toZeroV_ite _ (fun _ => toZeroV_trap _ _) (fun _ => ?_)
    -- Guard 4 (w__33): EL2 trap
    refine toZeroV_bind_zrov (by zrov_tac h32 h64) fun _ =>
      toZeroV_ite _ (fun _ => toZeroV_trap _ _) (fun _ => ?_)
    -- Leaf: X_read x.toNat 64 >>= AArch64_MemZero _ CacheType_Data
    exact toZeroV_leaf x s
  exact hTo s t rfl rfl rfl rfl h

/-- Existential-operand form (`ZeroOpsPrefix.zeroOps_prefix`). -/
theorem zeroOps_prefix (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4)
    (op2 : BitVec 3) (crm : BitVec 4) (x : BitVec 5) (s t : State)
    (hel0 : s.regs.PSTATE.EL = EL0)
    (h32 : noAArch32Above s.regs)
    (h64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (h : DC_ZVA_SysOpsWrite_4df78ae16ed9b1bc el op0 op1 crn op2 crm x.toNat s = .ok () t) :
    ∃ u v, u.regs = s.regs ∧ u.mem = s.mem ∧ u.events = s.events ∧ u.tags = s.tags ∧
      AArch64_MemZero v .CacheType_Data u = .ok () t := by
  obtain ⟨u, hr, hm, he, ht, hz⟩ :=
    zeroOpsPrefix_operand el op0 op1 crn op2 crm x s t hel0 h32 h64 h
  exact ⟨u, rd64 x s.regs, hr, hm, he, ht, hz⟩

end IsaWitness.Std.Leak
