/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.S3SysRegW.SpecialSvcrFp

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Regime IsaWitness.Std.SimdAccess
open IsaWitness.Std.Exception

namespace IsaWitness.ModelIface.Step.S3SysRegW
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [IsaWitness.ModelIface.Step.StepFacts]

/-- Step one EL1/EL2 EC=24 trap guard (e.g. `w__10` in all 6 timer handlers). -/
macro "timer_el12_trap_tac" h:ident ht:ident : tactic => `(tactic| (
  refine outAt_bind_pso (by pso_tac $h $ht) fun _ => outAt_ite _ (fun _ => ?_) (fun _ => ?_)
  · refine outAt_bind_el2 (by psoel2_tac $h $ht) fun _ hb =>
      outAt_ite _ (fun h2 => outAt_trap_el2 _ _ (hb h2) (by decide))
        (fun _ => outAt_trap_el1 _ _ (by decide))
))

/-- Step one EL2-only EC=24 trap guard. -/
macro "timer_el2_trap_tac" h:ident ht:ident : tactic => `(tactic| (
  refine outAt_bind_el2 (by psoel2_tac $h $ht) fun _ hb =>
    outAt_ite _ (fun h2 => outAt_trap_el2 _ _ (hb h2) (by decide)) (fun _ => ?_)
))

theorem CNTHPS_CTL_EL2_SysRegWrite_409af44f6007e1b5_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) (_hel3 : haveEL s.regs EL3 = true) (ht : 0 ≤ t ∧ t ≤ 31) :
    SysRegWriteOutcome s
      (CNTHPS_CTL_EL2_SysRegWrite_409af44f6007e1b5 el op0 op1 CRn op2 CRm t s) := by
  apply out_of_outAt
  unfold CNTHPS_CTL_EL2_SysRegWrite_409af44f6007e1b5
  out_hdr_tac h
  timer_el12_trap_tac h ht
  timer_el2_trap_tac h ht
  timer_el2_trap_tac h ht
  timer_el2_trap_tac h ht
  refine outAt_bind_pso (by pso_tac h ht) fun _ => outAt_ite _
    (fun _ => outAt_bind_pso (pso_xRead64 t ht) fun v => outAt_set_CNTHPS_CTL_EL2 s v) (fun _ => ?_)
  refine outAt_bind_pso (by pso_tac h ht) fun _ => outAt_ite _
    (fun _ => outAt_bind_pso (pso_xRead64 t ht) fun v => outAt_set_CNTHP_CTL_EL2 s v)
    (fun _ => outAt_bind_pso (pso_xRead64 t ht) fun v => outAt_set_CNTP_CTL_EL0 s v)

theorem CNTHVS_CTL_EL2_SysRegWrite_e967874807c6082c_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) (_hel3 : haveEL s.regs EL3 = true) (ht : 0 ≤ t ∧ t ≤ 31) :
    SysRegWriteOutcome s
      (CNTHVS_CTL_EL2_SysRegWrite_e967874807c6082c el op0 op1 CRn op2 CRm t s) := by
  apply out_of_outAt
  unfold CNTHVS_CTL_EL2_SysRegWrite_e967874807c6082c
  out_hdr_tac h
  timer_el12_trap_tac h ht
  timer_el2_trap_tac h ht
  timer_el2_trap_tac h ht
  refine outAt_bind_pso (by pso_tac h ht) fun _ => outAt_ite _
    (fun _ => outAt_bind_pso (pso_xRead64 t ht) fun v => outAt_set_CNTHVS_CTL_EL2 s v) (fun _ => ?_)
  refine outAt_bind_pso (by pso_tac h ht) fun _ => outAt_ite _
    (fun _ => outAt_bind_pso (pso_xRead64 t ht) fun v => outAt_set_CNTHV_CTL_EL2 s v)
    (fun _ => outAt_bind_pso (pso_xRead64 t ht) fun v => outAt_set_CNTV_CTL_EL0 s v)

theorem CNTHV_CVAL_EL2_SysRegWrite_16bd78456d53d9ab_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) (_hel3 : haveEL s.regs EL3 = true) (ht : 0 ≤ t ∧ t ≤ 31) :
    SysRegWriteOutcome s
      (CNTHV_CVAL_EL2_SysRegWrite_16bd78456d53d9ab el op0 op1 CRn op2 CRm t s) := by
  apply out_of_outAt
  unfold CNTHV_CVAL_EL2_SysRegWrite_16bd78456d53d9ab
  out_hdr_tac h
  timer_el12_trap_tac h ht
  timer_el2_trap_tac h ht
  timer_el2_trap_tac h ht
  refine outAt_bind_pso (by pso_tac h ht) fun _ => outAt_ite _
    (fun _ => outAt_bind_pso (pso_xRead64 t ht) fun v =>
      outAt_timer_write s .CNTHVS_CVAL_EL2 (by decide) v) (fun _ => ?_)
  refine outAt_bind_pso (by pso_tac h ht) fun _ => outAt_ite _
    (fun _ => outAt_bind_pso (pso_xRead64 t ht) fun v =>
      outAt_timer_write s .CNTHV_CVAL_EL2 (by decide) v)
    (fun _ => outAt_bind_pso (pso_xRead64 t ht) fun v =>
      outAt_timer_write s .CNTV_CVAL_EL0 (by decide) v)

end IsaWitness.ModelIface.Step.S3SysRegW
