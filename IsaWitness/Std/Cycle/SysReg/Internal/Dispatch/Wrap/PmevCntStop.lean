/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
import IsaWitness.Std.Cycle.Proof.DcVa.El2
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Defs
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenRun
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenProbe
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysSeedsExc
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysQB
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenHelpers
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenMdselr
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenSecState
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysCacheConfig
import all IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
public import IsaWitness.Std.Model.Regime
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenPre2
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenPre
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysPmuMask
import Lean

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-- The EL0 counter gate traps before reaching the index-dependent continuation. -/
private theorem cntGate {W : Footprint} {sX : State} (hFp : WriteFpOK W)
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hP : PerfOffAt W sX)
    (sdd tpm tge : BitVec 1) {k : SailM Unit} :
    G (ExecInvW W sX) (fun _ => False) (ExecW sX) (ExcTakenDone W sX) (do
      let w__13 ←
        (do
          let __do_lift ← Halted ()
          have __do_jp : Bool → SailM Bool := fun __do_lift => do
            let __do_lift ← pure (__do_lift && sdd == 1#1)
            have __do_jp : Bool → SailM Bool := fun __do_lift => pure (__do_lift && tpm == 1#1)
            if __do_lift = true then do
                let __do_lift ← __IMPDEF_boolean "EL3 trap priority when SDD == '1'"
                __do_jp __do_lift
              else do
                let __do_lift ← pure false
                __do_jp __do_lift
          if __do_lift = true then do
              let __do_lift ← HaveEL EL3
              __do_jp __do_lift
            else do
              let __do_lift ← pure false
              __do_jp __do_lift)
      if w__13 = true then sailThrow (exception.Error_Undefined ())
        else do
          let w__23 ←
            (do
              let __do_lift ← IsFeatureImplemented Feature.FEAT_PMUv3p9
              have __do_jp : Bool → SailM Bool := fun __do_lift =>
                if __do_lift = true then pure true
                else do
                  let w__19 ← IsFeatureImplemented Feature.FEAT_PMUv3p9
                  let __do_lift ← pure !w__19
                  if __do_lift = true then do
                      let w__20 ← readReg Register.PMUSERENR_EL0
                      let w__21 ← readReg Register.PMUSERENR_EL0
                      pure (_get_PMUSERENR_EL0_Type_ER w__20 +++ _get_PMUSERENR_EL0_Type_EN w__21 == 0#2)
                    else pure false
              if __do_lift = true then do
                  let __do_lift ←
                    (do
                      let w__15 ← readReg Register.PMUSERENR_EL0
                      let w__16 ← readReg Register.PMUSERENR_EL0
                      let w__17 ← readReg Register.PMUSERENR_EL0
                      pure
                          (_get_PMUSERENR_EL0_Type_UEN w__15 +++
                              (_get_PMUSERENR_EL0_Type_ER w__16 +++ _get_PMUSERENR_EL0_Type_EN w__17) ==
                            0#3))
                  __do_jp __do_lift
                else do
                  let __do_lift ← pure false
                  __do_jp __do_lift)
          if w__23 = true then do
              let w__25 ←
                (do
                  let __do_lift ← EL2Enabled ()
                  pure (__do_lift && tge == 1#1))
              if w__25 = true then AArch64_SystemAccessTrap EL2 24
                else AArch64_SystemAccessTrap EL1 24
            else k) := by
  simp only [bind_assoc]
  refine g_halted_bind ?_
  simp only [Bool.false_eq_true, Bool.false_and, ↓reduceIte, pure_bind, bind_assoc]
  refine g_bind_feature (f := .FEAT_PMUv3p9) ?_
  cases hf : featureAt sX.regs .FEAT_PMUv3p9
  · simp only [Bool.false_eq_true, ↓reduceIte, pure_bind, bind_assoc]
    refine g_bind_feature (f := .FEAT_PMUv3p9) ?_
    simp only [hf, Bool.not_false, ↓reduceIte, bind_assoc, pure_bind]
    refine g_readPMUSERENR_bind hP (fun _ _ _ er _ _ => ?_)
    refine g_readPMUSERENR_bind hP (fun _ en _ _ _ _ => ?_)
    simp only [er, en, BitVec.reduceAppend, beq_self_eq_true, ↓reduceIte, pure_bind, bind_assoc]
    refine g_bind_el2Enabled (fun b hb => ?_)
    cases b
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, pure_bind]
      exact DcVa.g_systemAccessTrap_any hFp ha64 _ _ (Or.inr (Or.inr rfl)) (fun _ _ => Or.inl rfl)
    · simp only [Bool.true_and, pure_bind]
      split
      · exact DcVa.g_systemAccessTrap_any hFp ha64 _ _ (Or.inr (Or.inr rfl)) (trapTarget_of_el2 hb)
      · exact DcVa.g_systemAccessTrap_any hFp ha64 _ _ (Or.inr (Or.inr rfl)) (fun _ _ => Or.inl rfl)
  · simp only [↓reduceIte, pure_bind, bind_assoc]
    refine g_readPMUSERENR_bind hP (fun _ _ _ _ uen _ => ?_)
    refine g_readPMUSERENR_bind hP (fun _ _ _ er _ _ => ?_)
    refine g_readPMUSERENR_bind hP (fun _ en _ _ _ _ => ?_)
    simp only [uen, er, en, BitVec.reduceAppend, beq_self_eq_true, ↓reduceIte, pure_bind, bind_assoc]
    refine g_bind_el2Enabled (fun b hb => ?_)
    cases b
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, pure_bind]
      exact DcVa.g_systemAccessTrap_any hFp ha64 _ _ (Or.inr (Or.inr rfl)) (fun _ _ => Or.inl rfl)
    · simp only [Bool.true_and, pure_bind]
      split
      · exact DcVa.g_systemAccessTrap_any hFp ha64 _ _ (Or.inr (Or.inr rfl)) (trapTarget_of_el2 hb)
      · exact DcVa.g_systemAccessTrap_any hFp ha64 _ _ (Or.inr (Or.inr rfl)) (fun _ _ => Or.inl rfl)


variable {W : Footprint} {sX : State}
private theorem cntStep {c : Prop} [Decidable c] {H : SailM Unit} {B : SailM Bool} {k : Bool → SailM Unit}
    (hh : G (ExecInvW W sX) (fun _ => False) (ExecW sX) (ExcTakenDone W sX) H) (hb : G (ExecInvW W sX) (fun _ => False) (ExecW sX) (ExcTakenDone W sX) (B >>= k)) :
    G (ExecInvW W sX) (fun _ => False) (ExecW sX) (ExcTakenDone W sX) ((if c then (H >>= fun _ => pure false) else B) >>= k) := by
  split
  · exact g_bind (Is := fun _ => False) (g_bind (Is := fun _ => False) hh (fun _ _ h => h.elim)) (fun _ _ h => h.elim)
  · exact hb

public theorem pmevCntStop (hFp : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1) (hP : PerfOffAt W sX)
    (el : BitVec 2) (op2 : BitVec 3) (crm : BitVec 4) (t : Int)
    (h2 : (crm == 2#4) = false) (h3 : (crm == 3#4) = false)
    (hx : ((crm == 15#4) && (op2 == 7#3)) = false)
    (k : Bool → SailM Unit) (hk : G (ExecInvW W sX) (fun _ => False) (ExecW sX) (ExcTakenDone W sX) (k true)) :
    G (ExecInvW W sX) (fun _ => False) (ExecW sX) (ExcTakenDone W sX)
      (AArch64_AutoGen_SysRegRead__seg2 el 3#2 3#3 14#4 op2 crm t >>= k) := by
  simp only [AArch64_AutoGen_SysRegRead__seg2, h2, h3, hx, BitVec.reduceBEq, Bool.and_false,
    Bool.false_and, Bool.and_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
  iterate 31
    refine cntStep ?_ ?_
    rotate_left
  · exact g_pure_bind true hk
  all_goals
    refine g_readPSTATE_bind (fun s hs => ((cycleExecReady_iff s).1 hs.1.1.1).1.user.el0) (fun ps hp => ?_)
    refine g_bind_same (g_of_ps ps_edscrRead) (fun _ => ?_)
    iterate 5 refine g_bind_same (g_of_ps (ps_readReg _)) (fun _ => ?_)
    simp only [hp, EL0, beq_self_eq_true, ↓reduceIte]
    exact cntGate hFp ha64 hP _ _ _

end IsaWitness.Std.Cycle.Proof.SysGen
