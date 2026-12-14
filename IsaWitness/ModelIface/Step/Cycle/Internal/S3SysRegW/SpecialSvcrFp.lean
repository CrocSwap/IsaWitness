/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.S3SysRegW.SpecialKit

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Regime IsaWitness.Std.SimdAccess
open IsaWitness.Std.Exception

namespace IsaWitness.ModelIface.Step.S3SysRegW
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [IsaWitness.ModelIface.Step.StepFacts]

/-- Close a `PsO s m` subgoal in linear DFS time (never unfolds `PsO`). -/
macro "pso_tac" h:ident ht:ident : tactic => `(tactic| (
  repeat (
    first
    | exact pso_pure _ _
    | exact pso_readReg _ _
    | exact pso_feature _ _
    | exact pso_haveEL _ _
    | exact pso_el2Enabled $h
    | exact pso_xRead64 _ $ht
    | exact pso_physicalCountInt _
    | with_reducible apply pso_bind_assoc
    | with_reducible apply pso_bind_pure
    | with_reducible apply pso_bind_ite
    | with_reducible apply pso_bind
    | apply pso_ite
    | (with_reducible intro _)
  )
))

/-- Close a `PsOEL2 s m` subgoal in linear DFS time (never unfolds `PsOEL2`). -/
macro "psoel2_tac" h:ident ht:ident : tactic => `(tactic| (
  repeat (
    first
    | exact psoel2_el2Enabled $h
    | exact psoel2_pure_false _
    | (exact psoel2_pure_of (fun hc => by
        try simp only [Bool.false_and, Bool.and_false, Bool.and_eq_true] at hc
        first
        | exact hc.1
        | exact hc.1.1
        | exact (‹_ → SimdAccess.el2At _ = true› hc)
        | exact (‹_ → SimdAccess.el2At _ = true› hc.1)
        | exact (‹_ → SimdAccess.el2At _ = true› hc.1.1)
        | cases hc
        | assumption))
    | with_reducible apply psoel2_bind_assoc
    | with_reducible apply psoel2_bind_pure
    | with_reducible apply psoel2_bind_ite
    | with_reducible apply psoel2_bind_el2
    | apply psoel2_ite
    | (exact psoel2_of_el2 (by pso_tac $h $ht)
        (by exact ‹_ = true → SimdAccess.el2At _ = true› ‹_ = true›))
    | exact pso_pure _ _
    | exact pso_readReg _ _
    | exact pso_feature _ _
    | exact pso_haveEL _ _
    | exact pso_el2Enabled $h
    | (with_reducible intro _)
  )
))

/-- Step EL0 header (`readReg`/`EDSCR_read`/`if PSTATE.EL == EL0`). -/
macro "out_hdr_tac" h:ident : tactic => `(tactic| (
  repeat (
    first
    | with_reducible apply outAt_bind_readReg
    | (with_reducible apply outAt_bind_edscr; intro _)
    | (apply outAt_ite_true; · (simp only [pstate_get_eq, ($h).el0, beq_self_eq_true]))
  )
))

/-- Step the standard `Halted () && ... && ...` (`w__14`) EL3-priority guard to `false`. -/
macro "out_w14_tac" h:ident : tactic => `(tactic| (
  with_reducible apply outAt_bind_assoc
  with_reducible apply outAt_bind_halted $h
  apply outAt_bind_ite_false; · rfl
  with_reducible apply outAt_bind_assoc
  with_reducible apply outAt_bind_pure
  with_reducible apply outAt_bind_assoc
  with_reducible apply outAt_bind_pure
  apply outAt_bind_ite_false; · simp only [Bool.false_and]
  with_reducible apply outAt_bind_assoc
  with_reducible apply outAt_bind_pure
  with_reducible apply outAt_bind_pure
  apply outAt_ite_false; · simp only [Bool.false_and]
))

/-- Step an immediate `Halted ()`-gated `w__14` / `w__36` or `HaveEL EL3` guard. -/
macro "out_guard_tac" h:ident hel3:ident : tactic => `(tactic| (
  repeat (
    first
    | with_reducible apply outAt_bind_assoc
    | with_reducible apply outAt_bind_pure
    | with_reducible apply outAt_bind_halted $h
    | with_reducible apply outAt_bind_haveEL
    | (with_reducible apply outAt_bind_ite_true; · (simp only [($h).cptrEl3Esm, ($hel3),
        Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true,
        Bool.not_false, Bool.not_true, beq_self_eq_true, *]; first | done | rfl | decide))
    | (with_reducible apply outAt_bind_ite_false; · (simp only [($h).cptrEl3Esm, ($hel3),
        Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true,
        Bool.not_false, Bool.not_true, beq_self_eq_true, *]; first | done | rfl | decide))
    | (apply outAt_ite_true; · (simp only [($h).cptrEl3Esm, ($hel3),
        Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true,
        Bool.not_false, Bool.not_true, beq_self_eq_true, *]; first | done | rfl | decide))
    | (apply outAt_ite_false; · (simp only [($h).cptrEl3Esm, ($hel3),
        Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true,
        Bool.not_false, Bool.not_true, beq_self_eq_true, *]; first | done | rfl | decide))
    | exact outAt_undef _
    | exact outAt_trap_el3 _ _ (by decide)
  )
))

theorem NZCV_SysRegWrite_a24ec14709a57410_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) (_hel3 : haveEL s.regs EL3 = true) (ht : 0 ≤ t ∧ t ≤ 31) :
    SysRegWriteOutcome s
      (NZCV_SysRegWrite_a24ec14709a57410 el op0 op1 CRn op2 CRm t s) := by
  apply out_of_outAt
  unfold NZCV_SysRegWrite_a24ec14709a57410
  out_hdr_tac h
  refine outAt_bind_pso (pso_xRead64 t ht) fun _ => outAt_nzcv_writes s _ _ _ _

theorem DAIF_SysRegWrite_523f21b562245414_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) (_hel3 : haveEL s.regs EL3 = true) (ht : 0 ≤ t ∧ t ≤ 31) :
    SysRegWriteOutcome s
      (DAIF_SysRegWrite_523f21b562245414 el op0 op1 CRn op2 CRm t s) := by
  apply out_of_outAt
  unfold DAIF_SysRegWrite_523f21b562245414
  out_hdr_tac h
  refine outAt_bind_pso (by pso_tac h ht) fun _ => outAt_ite _ (fun _ => ?_) (fun _ => ?_)
  · refine outAt_bind_el2 (by psoel2_tac h ht) fun _ hb =>
      outAt_ite _ (fun h2 => outAt_trap_el2 s _ (hb h2) (by decide))
        (fun _ => outAt_trap_el1 s _ (by decide))
  · refine outAt_bind_pso (pso_xRead64 t ht) fun _ => outAt_daif_writes s _ _ _ _

theorem SVCR_SysRegWrite_6af153139ced98f4_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) (hel3 : haveEL s.regs EL3 = true) (_ht : 0 ≤ t ∧ t ≤ 31) :
    SysRegWriteOutcome s
      (SVCR_SysRegWrite_6af153139ced98f4 el op0 op1 CRn op2 CRm t s) := by
  apply out_of_outAt
  unfold SVCR_SysRegWrite_6af153139ced98f4
  out_hdr_tac h
  out_w14_tac h
  refine outAt_bind_pso (by pso_tac h _ht) fun _ => outAt_ite _ (fun _ => ?_) (fun _ => ?_)
  · refine outAt_bind_el2 (by psoel2_tac h _ht) fun _ hb =>
      outAt_ite _ (fun h2 => outAt_trap_el2 s _ (hb h2) (by decide))
        (fun _ => outAt_trap_el1 s _ (by decide))
  refine outAt_bind_el2 (by psoel2_tac h _ht) fun _ hb =>
    outAt_ite _ (fun h2 => outAt_trap_el2 s _ (hb h2) (by decide)) (fun _ => ?_)
  refine outAt_bind_el2 (by psoel2_tac h _ht) fun _ hb =>
    outAt_ite _ (fun h2 => outAt_trap_el2 s _ (hb h2) (by decide)) (fun _ => ?_)
  refine outAt_bind_el2 (by psoel2_tac h _ht) fun _ hb =>
    outAt_ite _ (fun h2 => outAt_trap_el2 s _ (hb h2) (by decide)) (fun _ => ?_)
  out_guard_tac h hel3

theorem FPCR_SysRegWrite_b4b7f4f4f63e39e4_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) (_hel3 : haveEL s.regs EL3 = true) (ht : 0 ≤ t ∧ t ≤ 31) :
    SysRegWriteOutcome s
      (FPCR_SysRegWrite_b4b7f4f4f63e39e4 el op0 op1 CRn op2 CRm t s) := by
  apply out_of_outAt
  unfold FPCR_SysRegWrite_b4b7f4f4f63e39e4
  out_hdr_tac h
  out_w14_tac h
  refine outAt_bind_pso (by pso_tac h ht) fun _ => outAt_ite _ (fun _ => ?_) (fun _ => ?_)
  · refine outAt_bind_el2 (by psoel2_tac h ht) fun _ hb =>
      outAt_ite _ (fun h2 => outAt_trap_el2 s _ (hb h2) (by decide))
        (fun _ => outAt_trap_el1 s _ (by decide))
  refine outAt_bind_el2 (by psoel2_tac h ht) fun _ hb =>
    outAt_ite _ (fun h2 => outAt_trap_el2 s _ (hb h2) (by decide)) (fun _ => ?_)
  refine outAt_bind_el2 (by psoel2_tac h ht) fun _ hb =>
    outAt_ite _ (fun h2 => outAt_trap_el2 s _ (hb h2) (by decide)) (fun _ => ?_)
  refine outAt_bind_el2 (by psoel2_tac h ht) fun _ hb =>
    outAt_ite _ (fun h2 => outAt_trap_el2 s _ (hb h2) (by decide)) (fun _ => ?_)
  refine outAt_bind_pso (by pso_tac h ht) fun _ => outAt_ite _ (fun _ => ?_) (fun _ => ?_)
  · out_guard_tac h _hel3
  · refine outAt_bind_pso (pso_xRead64 t ht) fun v => outAt_set_FPCR s v

theorem FPSR_SysRegWrite_d0a803d1b7d0c76d_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) (_hel3 : haveEL s.regs EL3 = true) (ht : 0 ≤ t ∧ t ≤ 31) :
    SysRegWriteOutcome s
      (FPSR_SysRegWrite_d0a803d1b7d0c76d el op0 op1 CRn op2 CRm t s) := by
  apply out_of_outAt
  unfold FPSR_SysRegWrite_d0a803d1b7d0c76d
  out_hdr_tac h
  out_w14_tac h
  refine outAt_bind_pso (by pso_tac h ht) fun _ => outAt_ite _ (fun _ => ?_) (fun _ => ?_)
  · refine outAt_bind_el2 (by psoel2_tac h ht) fun _ hb =>
      outAt_ite _ (fun h2 => outAt_trap_el2 s _ (hb h2) (by decide))
        (fun _ => outAt_trap_el1 s _ (by decide))
  refine outAt_bind_el2 (by psoel2_tac h ht) fun _ hb =>
    outAt_ite _ (fun h2 => outAt_trap_el2 s _ (hb h2) (by decide)) (fun _ => ?_)
  refine outAt_bind_el2 (by psoel2_tac h ht) fun _ hb =>
    outAt_ite _ (fun h2 => outAt_trap_el2 s _ (hb h2) (by decide)) (fun _ => ?_)
  refine outAt_bind_el2 (by psoel2_tac h ht) fun _ hb =>
    outAt_ite _ (fun h2 => outAt_trap_el2 s _ (hb h2) (by decide)) (fun _ => ?_)
  refine outAt_bind_pso (by pso_tac h ht) fun _ => outAt_ite _ (fun _ => ?_) (fun _ => ?_)
  · out_guard_tac h _hel3
  · refine outAt_bind_pso (pso_xRead64 t ht) fun v => outAt_fpsr_write s v

end IsaWitness.ModelIface.Step.S3SysRegW
