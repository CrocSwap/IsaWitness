/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Defs
public import IsaWitness.Std.Cycle.SysReg.Internal.WrapW.WriteXPin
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

/-!
# DISPRES W3: `AArch64_SysRegWrite`, encodings with `op0 ∉ {2, 3}`

Every wrapper guard tests `op0 = 2` or `op0 = 3`, so here the wrapper is the draws, the `X[t]` read, the PMU counter
mask, the dispatch and its tail. The dispatcher enters as `hAG` (its terminal fact, `okT.AArch64_AutoGen_SysRegWrite`
on the dispatch branch).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false

public section

/-- The dispatcher's terminal fact, as the wrapper cases consume it. -/
abbrev AutoWriteGT (W : Footprint) (sX : State) : Prop :=
  ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int),
    0 ≤ t ∧ t ≤ 31 → GT W sX (AArch64_AutoGen_SysRegWrite el op0 op1 CRn op2 CRm t)

-- the weak-mode `X[t]` write (the wrapper's `restore_xt` tail)
open Lean Elab Command in
run_cmd liftTermElabM do
  unless ← sysEnsure ``ArmFull.Functions.set_R 2 400000 [] do throwError "okW set_R failed"

/-- The dispatcher as a terminal bind, from `hAG` (burn-5's `ge_sysRegWrite_autoGen_bind` shape). -/
theorem ge_autoWrite_bind {W : Footprint} {sX : State} {ε β : Type} (hAG : AutoWriteGT W sX)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht : 0 ≤ t ∧ t ≤ 31) {k : Unit → SailME ε β}
    (hk : ∀ v, GE (ExecW sX) (ExecW sX) (ExecW sX) (ExcTakenDone W sX) (k v)) :
    GE (ExecInvW W sX) (ExecW sX) (ExecW sX) (ExcTakenDone W sX)
      (monadLift (AArch64_AutoGen_SysRegWrite el op0 op1 CRn op2 CRm t) >>= k) :=
  ge_bind (ge_monadLift (hAG el op0 op1 CRn op2 CRm t ht)) hk (fun _ h => h)

open Lean Elab Tactic Meta in
/-- Succeeds iff the goal's program, a lift peeled, is a call of `n` (not a bind). -/
elab "w_head_is " n:ident : tactic => withMainContext do
  let gt ← instantiateMVars (← (← getMainGoal).getType)
  unless gt.isAppOf ``G || gt.isAppOf ``GE do throwError "not G"
  let some gp := gt.getAppArgs.back? | throwError "no program"
  let mut y := gp.consumeMData
  for _ in [0:4] do
    if y.isAppOf ``liftM || y.isAppOf ``monadLift || y.isAppOf ``MonadLift.monadLift || y.isAppOf ``ExceptT.lift then
      y := (y.getAppArgs.back!).consumeMData
  let some c := y.getAppFn.consumeMData.constName? | throwError "no head"
  let ns ← realizeGlobalConstNoOverload n
  if c != ns then throwError "head {c} is not {ns}"

open Lean Elab Tactic Meta in
/-- Strict `sys_first_is`: succeeds iff the goal is a `G`/`GE` of a bind whose first action (lifts peeled) calls `n`. -/
elab "w_first_is " n:ident : tactic => withMainContext do
  let gt ← instantiateMVars (← (← getMainGoal).getType)
  unless gt.isAppOf ``G || gt.isAppOf ``GE do throwError "not G"
  let some gp := gt.getAppArgs.back? | throwError "no program"
  let gp := gp.consumeMData
  unless gp.isAppOfArity ``Bind.bind 6 do throwError "not a bind"
  let mut y := (gp.getArg! 4).consumeMData
  for _ in [0:4] do
    if y.isAppOf ``liftM || y.isAppOf ``monadLift || y.isAppOf ``MonadLift.monadLift || y.isAppOf ``ExceptT.lift then
      y := (y.getAppArgs.back!).consumeMData
  let some c := y.getAppFn.consumeMData.constName? | throwError "no head"
  let ns ← realizeGlobalConstNoOverload n
  if c != ns then throwError "first action {c} is not {ns}"

open Lean Elab Tactic Meta in
/-- Succeeds iff the goal is in the terminal mode: pre `ExecInvW`, post `ExecW`. -/
elab "w_is_t" : tactic => withMainContext do
  let gt ← instantiateMVars (← (← getMainGoal).getType)
  unless gt.isAppOf ``G || gt.isAppOf ``GE do throwError "not G"
  let args := gt.getAppArgs
  let k := if gt.isAppOf ``G then 0 else 0
  let pre := args[k]!
  let is := args[k+1]!
  unless pre.isAppOf ``ExecInvW && is.isAppOf ``ExecW do throwError "not terminal"

set_option hygiene false in
local macro_rules | `(tactic| sys_step) => `(tactic| first
  | (w_first_is X_read; guard_hyp hF : GprFixed W t; refine ge_xread_pin t ht (fun _ hv => ?_); obtain rfl := hv hF)
  | (w_first_is X_read; refine ge_xread_pin t ht (fun _ _ => ?_))
  | (w_head_is ite; refine ge_ite_neg ?hc ?_; case hc => simp only [bne_self_eq_false, Bool.false_eq_true, not_false_eq_true])
  | (w_head_is X_set; guard_hyp hF : ¬ GprFixed W t; exact ge_monadLift (g_of_ps (ps_xset_mem hWd t ht _ hF)))
  | (w_head_is AArch64_AutoGen_SysRegWrite; w_is_t; exact hAG _ _ _ _ _ _ _ ht))

set_option maxHeartbeats 4000000 in
theorem wrapWrite_other {W : Footprint} {sX : State} (hFp : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (hWd : W.Pairwise Exception.Disj) (hT : EL3SysTrapsAt W sX) (hP : PerfOffAt W sX) (hS : SpmOffAt W sX)
    (hAG : AutoWriteGT W sX) (op0 op1 crn crm op2 t : Int) (ht : 0 ≤ t ∧ t ≤ 31) (h2 : op0 ≠ 2) (h3 : op0 ≠ 3) :
    GT W sX (AArch64_SysRegWrite op0 op1 crn crm op2 t) := by
  have e2 : (op0 == 2) = false := by simpa using h2
  have e3 : (op0 == 3) = false := by simpa using h3
  unfold AArch64_SysRegWrite
  refine g_runSME ?_
  simp only [e2, e3, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte, pure_bind]
  by_cases hF : GprFixed W t
  all_goals sys_steps
  all_goals (intro l hl; cases hl)

end
end IsaWitness.Std.Cycle.Proof.SysGen
