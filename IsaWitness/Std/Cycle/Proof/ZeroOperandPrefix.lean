/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1NonMem
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1Lift
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleExplicitV2
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSkeleton
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleMemCallDischarge
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleMemCallPure
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSysCore
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSysFrames.F03
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleWalkNoExplicit
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleWalkTranslate
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleTranslateAux
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Walk.Translate
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Walk.Oracle
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Walk.Descriptor
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Walk.MPAM
import IsaWitness.Std.Arch.Memory.Internal.StoreProof
import IsaWitness.Std.Kit.SysTableCore
import IsaWitness.Std.Model.Closure.Core.Defs
import IsaWitness.Std.Kit.LoadStore.RegOffset
import IsaWitness.Std.Arch.Exception.Feat
import IsaWitness.Std.Model.Regime
import IsaWitness.Std.Arch.Translate.Internal.L2.TopFrame
public import IsaWitness.Std.Cycle.Proof.ZeroWalkTyped
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1DcZva
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import IsaWitness.Std.Cycle.Proof.S3PacKeyed
public import IsaWitness.Std.Cycle.Proof.ZeroOperandKit

/-! # D378/A26 ZeroOperandImage, part A (prefix): the DC ZVA operand is `X[Rt]`

`zeroOpsPrefix_operand`: every returning EL0 branch of `DC_ZVA_SysOpsWrite` reaches `AArch64_MemZero v .CacheType_Data`
after a read-only prefix, with `v = rd64 x s.regs`, the value of the register operand at the call state. (This is
`zeroOps_prefix` with the operand pinned.) -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Forms.AddSubShift (rd64)
namespace IsaWitness.Std.Leak
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 40000

/-- A read-only step (copy of `ZeroOpsPrefix.zr_step`). -/
local macro "zrv_stepV" : tactic => `(tactic| repeat' first
  | ev_beta
  | ev_jp
  | ev_hyp
  | (ev_head Bind.bind; refine zrv_bind ?_ (fun _ => ?_))
  | (ev_head ite; refine zrv_ite _ ?_ ?_)
  | (ev_head dite; refine zrv_dite _ (fun _ => ?_) (fun _ => ?_))
  | (ev_head Functor.map; refine zrv_map _ ?_)
  | (ev_head Pure.pure; exact zrv_pure _)
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.readReg; exact zrv_readRegP _)
  | (ev_head ArmFull.readReg; exact zrv_readReg _)
  | (ev_head ArmFull.assert; exact zrv_assert _ _)
  | (ev_head EStateM.throw; exact zrv_throw _)
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.occLabel; exact zrv_occ _)
  | (ev_head ArmFull.occLabel; exact zrv_occLabel _)
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.chooseAt; exact zrv_chooseAt _ _)
  | (ev_head ArmFull.Functions.EL2Enabled; exact zrv_el2Enabled)
  | (ev_head ArmFull.Functions.IsFeatureImplemented; exact zrv_isFeatureImplemented _)
  | (ev_head ArmFull.Functions.HaveEL; exact zrv_haveEL _)
  | (ev_head ArmFull.Functions.X_read; exact zrv_xRead _)
  | (ev_head ArmFull.Functions.AArch64_SystemAccessTrap; exact zrv_noOk (systemAccessTrap_noOk _ _))
  | ev_unfold_head)

private theorem applyV {x : BitVec 5} {m : SailM Unit} {s t : State} (h : m s = .ok () t) (hm : ToZeroV x m) :
    ∃ u, u.regs = s.regs ∧ u.mem = s.mem ∧ u.events = s.events ∧ u.tags = s.tags ∧
      AArch64_MemZero (rd64 x s.regs) .CacheType_Data u = .ok () t := hm s t h

local macro "to_zero_stepV" : tactic => `(tactic| repeat' first
  | ev_beta
  | ev_jp
  | ev_hyp
  | (ev_head Bind.bind; with_reducible exact toZeroV_leaf _)
  | (ev_head Bind.bind; refine toZeroV_bind (by zrv_stepV; done) (fun _ => ?_))
  | (ev_head ite; refine toZeroV_ite _ ?_ ?_)
  | (ev_head ArmFull.Functions.AArch64_SystemAccessTrap; exact toZeroV_trap (systemAccessTrap_noOk _ _)))

/-- **The DC ZVA operand is `X[Rt]`.** -/
public theorem zeroOpsPrefix_operand (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4)
    (op2 : BitVec 3) (crm : BitVec 4) (x : BitVec 5) :
    ∀ (s t : State), s.regs.PSTATE.EL = EL0 →
      DC_ZVA_SysOpsWrite_4df78ae16ed9b1bc el op0 op1 crn op2 crm x.toNat s = .ok () t →
    ∃ u, u.regs = s.regs ∧ u.mem = s.mem ∧ u.events = s.events ∧ u.tags = s.tags ∧
      AArch64_MemZero (rd64 x s.regs) .CacheType_Data u = .ok () t := by
  intro s t hel h
  unfold DC_ZVA_SysOpsWrite_4df78ae16ed9b1bc at h
  have hp : (ArmFull.readReg Register.PSTATE : SailM ProcState) s = .ok s.regs.PSTATE s := rfl
  have hk := bind_ok_val s.regs.PSTATE h (fun _ _ he => by rw [hp] at he; cases he; exact ⟨rfl, rfl⟩)
  simp only [hel, beq_self_eq_true, ↓reduceIte] at hk
  exact applyV hk (by to_zero_stepV)

end IsaWitness.Std.Leak
