/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.S3SysRegW.SpecialTimersA

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Regime IsaWitness.Std.SimdAccess
open IsaWitness.Std.Exception

namespace IsaWitness.ModelIface.Step.S3SysRegW
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [IsaWitness.ModelIface.Step.StepFacts]

theorem CNTHP_CVAL_EL2_SysRegWrite_ead9355a45d8e73b_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) (_hel3 : haveEL s.regs EL3 = true) (ht : 0 ≤ t ∧ t ≤ 31) :
    SysRegWriteOutcome s
      (CNTHP_CVAL_EL2_SysRegWrite_ead9355a45d8e73b el op0 op1 CRn op2 CRm t s) := by
  apply out_of_outAt
  unfold CNTHP_CVAL_EL2_SysRegWrite_ead9355a45d8e73b
  out_hdr_tac h
  timer_el12_trap_tac h ht
  timer_el2_trap_tac h ht
  timer_el2_trap_tac h ht
  timer_el2_trap_tac h ht
  refine outAt_bind_pso (by pso_tac h ht) fun _ => outAt_ite _
    (fun _ => outAt_bind_pso (pso_xRead64 t ht) fun v =>
      outAt_timer_write s .CNTHPS_CVAL_EL2 (by decide) v) (fun _ => ?_)
  refine outAt_bind_pso (by pso_tac h ht) fun _ => outAt_ite _
    (fun _ => outAt_bind_pso (pso_xRead64 t ht) fun v =>
      outAt_timer_write s .CNTHP_CVAL_EL2 (by decide) v)
    (fun _ => outAt_bind_pso (pso_xRead64 t ht) fun v =>
      outAt_timer_write s .CNTP_CVAL_EL0 (by decide) v)

theorem CNTP_TVAL_EL0_SysRegWrite_eccdee10d8c7f39e_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) (_hel3 : haveEL s.regs EL3 = true) (ht : 0 ≤ t ∧ t ≤ 31) :
    SysRegWriteOutcome s
      (CNTP_TVAL_EL0_SysRegWrite_eccdee10d8c7f39e el op0 op1 CRn op2 CRm t s) := by
  apply out_of_outAt
  unfold CNTP_TVAL_EL0_SysRegWrite_eccdee10d8c7f39e
  out_hdr_tac h
  timer_el12_trap_tac h ht
  timer_el2_trap_tac h ht
  timer_el2_trap_tac h ht
  timer_el2_trap_tac h ht
  refine outAt_bind_pso (by pso_tac h ht) fun _ => outAt_ite _
    (fun _ => outAt_bind_pso (pso_xRead64 t ht) fun _ =>
      outAt_bind_pso (pso_physicalCountInt s) fun _ =>
        outAt_timer_write s .CNTHPS_CVAL_EL2 (by decide) _) (fun _ => ?_)
  refine outAt_bind_pso (by pso_tac h ht) fun _ => outAt_ite _
    (fun _ => outAt_bind_pso (pso_xRead64 t ht) fun _ =>
      outAt_bind_pso (pso_physicalCountInt s) fun _ =>
        outAt_timer_write s .CNTHP_CVAL_EL2 (by decide) _) (fun _ => ?_)
  refine outAt_bind_pso (by pso_tac h ht) fun _ => outAt_ite _
    (fun _ => outAt_bind_pso (pso_xRead64 t ht) fun _ =>
      outAt_bind_pso (pso_physicalCountInt s) fun _ =>
        outAt_bind_pso (pso_readReg s _) fun _ =>
          outAt_timer_write s .CNTP_CVAL_EL0 (by decide) _)
    (fun _ => outAt_bind_pso (pso_xRead64 t ht) fun _ =>
      outAt_bind_pso (pso_physicalCountInt s) fun _ =>
        outAt_timer_write s .CNTP_CVAL_EL0 (by decide) _)

theorem CNTHV_TVAL_EL2_SysRegWrite_b6bfac5d17f766fc_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) (_hel3 : haveEL s.regs EL3 = true) (ht : 0 ≤ t ∧ t ≤ 31) :
    SysRegWriteOutcome s
      (CNTHV_TVAL_EL2_SysRegWrite_b6bfac5d17f766fc el op0 op1 CRn op2 CRm t s) := by
  apply out_of_outAt
  unfold CNTHV_TVAL_EL2_SysRegWrite_b6bfac5d17f766fc
  out_hdr_tac h
  timer_el12_trap_tac h ht
  timer_el2_trap_tac h ht
  timer_el2_trap_tac h ht
  refine outAt_bind_pso (by pso_tac h ht) fun _ => outAt_ite _
    (fun _ => outAt_bind_pso (pso_xRead64 t ht) fun _ =>
      outAt_bind_pso (pso_physicalCountInt s) fun _ =>
        outAt_timer_write s .CNTHVS_CVAL_EL2 (by decide) _) (fun _ => ?_)
  refine outAt_bind_pso (by pso_tac h ht) fun _ => outAt_ite _
    (fun _ => outAt_bind_pso (pso_xRead64 t ht) fun _ =>
      outAt_bind_pso (pso_physicalCountInt s) fun _ =>
        outAt_timer_write s .CNTHV_CVAL_EL2 (by decide) _) (fun _ => ?_)
  refine outAt_bind_pso (by pso_tac h ht) fun _ => outAt_ite _
    (fun _ => outAt_bind_pso (pso_xRead64 t ht) fun _ =>
      outAt_bind_pso (pso_physicalCountInt s) fun _ =>
        outAt_bind_pso (pso_readReg s _) fun _ =>
          outAt_timer_write s .CNTV_CVAL_EL0 (by decide) _)
    (fun _ => outAt_bind_pso (pso_xRead64 t ht) fun _ =>
      outAt_bind_pso (pso_physicalCountInt s) fun _ =>
        outAt_timer_write s .CNTV_CVAL_EL0 (by decide) _)

end IsaWitness.ModelIface.Step.S3SysRegW
