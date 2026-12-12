/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.DcVa.KitIcP
import all IsaWitness.Std.Cycle.Proof.DcVa.KitIcP
public import IsaWitness.Std.Cycle.Proof.DcVa.KitDcP
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenGDefs
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenProbe
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenRun
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenP
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenStepP
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken
import all IsaWitness.Std.Cycle.Proof.DcVa.El2
import all IsaWitness.Std.Cycle.Proof.DcVa.Ops
import all IsaWitness.Std.Cycle.Proof.DcVa.DC
import all IsaWitness.Std.Cycle.Proof.DcVa.IC
import all IsaWitness.Std.Cycle.Proof.DcVa.Kit
import all IsaWitness.Std.Cycle.Proof.DcVa.KitBaseP
import all IsaWitness.Std.Model.Regime
import IsaWitness.Std.Cycle.Proof.S3SysOpsWCall
import all IsaWitness.Std.Cycle.Proof.DcVa.KitDcP

/-! # The leaf driver `dc_stepsP` for the 15 DC / IC / ZVA leaves in the census shape (SysInstrErrors item 6) -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Std.Regime
open IsaWitness.Std.Cycle.Proof.DcVa

namespace IsaWitness.Std.Cycle.Proof.SysGen.DcVa
set_option autoImplicit false

public section

variable {W : Footprint} {sX : State}

/-! ## Leaf heads for `sys_stepP` -/

set_option maxHeartbeats 4000000 in
set_option hygiene false in
macro_rules | `(tactic| sys_stepP) => `(tactic| first
  | sys_norm
  | (ev_head ite; first
      | (refine g_ite_pos ?_ ?_; focus (simp only [hEL, EL0, EL1, EL2, EL3]; done))
      | (refine g_ite_neg ?_ ?_; focus (simp only [hEL, EL0, EL1, EL2, EL3]; done))
      | (refine g_ite_pos ?_ ?_; focus (sys_closed; decide))
      | (refine g_ite_neg ?_ ?_; focus (sys_closed; decide))
      | (refine g_ite_neg ?_ ?_; focus (simp only [Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true, Bool.false_or, Bool.or_false, Bool.true_or, Bool.or_true, Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false, not_false_eq_true, not_true_eq_false, Bool.not_eq_true, Bool.not_eq_false]; done))
      | (refine g_ite_pos ?_ ?_; focus (simp only [Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true, Bool.false_or, Bool.or_false, Bool.true_or, Bool.or_true, Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false, not_false_eq_true, not_true_eq_false, Bool.not_eq_true, Bool.not_eq_false]; done))
      | refine g_iteH (fun h => ?_) (fun h => ?_))
  | (ev_head Bind.bind; refine g_readPSTATE_el0P (fun v hEL => ?_))
  | (sys_bind_head ArmFull.readReg; refine g_bind_same (g_of_psP (ps_readRegP _)) (fun _ => ?_))
  | (ev_head AArch64_IC__1; exact g_icPoUP hDc _)
  | (ev_head AArch64_DC; exact g_dcByVaP hDc _ _ _ _ (by decide) (by decide) (by decide) (by decide))
  | (ev_head IsFeatureImplemented; exact g_of_psP (ps_isFeatureImplementedP _))
  | (ev_head X_read; exact g_xRead64 _ ht))

open Lean Elab Tactic in
/-- `sys_stepP` to a fixpoint over all goals, each step under its own heartbeat budget (as `dc_steps`). -/
elab "dc_stepsP" : tactic => do
  let hb : Nat := 55000
  let mut fuel := 4000
  while fuel > 0 do
    fuel := fuel - 1
    let gs ← getGoals
    if gs.isEmpty then break
    let mut out : List MVarId := []
    let mut progress := false
    for g in gs do
      if ← g.isAssigned then continue
      let s ← saveState
      setGoals [g]
      let ok ← tryCatchRuntimeEx
        (do
          withTheReader Core.Context (fun c => { c with maxHeartbeats := hb * 1000 }) do
            Core.withCurrHeartbeats (evalTactic (← `(tactic| sys_stepP)))
          pure true)
        (fun _ => do s.restore; pure false)
      if ok then
        progress := true
        out := out ++ (← getGoals)
      else
        out := out ++ [g]
    setGoals out
    if !progress then break


end

end IsaWitness.Std.Cycle.Proof.SysGen.DcVa
