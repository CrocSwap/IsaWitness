module
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenArmPS
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenRun
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenProbe
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.UserView.Entry.Internal.CycleEntryNoME
import all IsaWitness.Std.Arch.Exception.Internal.EntryLiveness
import IsaWitness.Std.Model.Agree
import all IsaWitness.Std.Cycle.Proof.S3PartTaken
import IsaWitness.Std.Cycle.Proof.S3SysOpsWCall
import IsaWitness.Std.Cycle.Proof.S3UserSysReg
import all IsaWitness.Std.Cycle.Kit.Receipt.Internal.ReadAbort
import all IsaWitness.Std.Cycle.Proof.S3ExcCallsRunOK
import all IsaWitness.Std.Cycle.Proof.S3RctxStep
import all IsaWitness.Std.Cycle.Proof.S3EsbStep
import all IsaWitness.Std.Model.Regime
import IsaWitness.Std.Model.EndOfDecode
import IsaWitness.Std.Arch.Exception.Internal.Run

public import IsaWitness.Std.Cycle.Proof.DcVa.Defs
public import IsaWitness.Std.Cycle.Proof.DcVa.El2
import all IsaWitness.Std.Cycle.Proof.DcVa.El2
public import IsaWitness.Std.Cycle.Proof.DcVa.Translate
import all IsaWitness.Std.Cycle.Proof.DcVa.Translate
public import IsaWitness.Std.Cycle.Proof.DcVa.Ops
import all IsaWitness.Std.Cycle.Proof.DcVa.Ops
public import IsaWitness.Std.Cycle.Proof.DcVa.DC
import all IsaWitness.Std.Cycle.Proof.DcVa.DC
public import IsaWitness.Std.Cycle.Proof.DcVa.IC
import all IsaWitness.Std.Cycle.Proof.DcVa.IC

/-! # Leaf driver for the 14 EL0 by-VA DC/IC leaves (`dc_steps`) -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Std.Regime

open IsaWitness.Std.Cycle.Proof.DcVa

namespace IsaWitness.Std.Cycle.Proof.SysGen.DcVa
set_option autoImplicit false

public section

variable {W : Footprint} {sX : State}

theorem g_xRead64 {Pre Iw E : State → Prop} (t : Int) (ht : 0 ≤ t ∧ t ≤ 31) :
    G Pre Pre Iw E (X_read t 64) := fun s hs => by
  obtain ⟨v, h⟩ := IsaWitness.Std.Cycle.Proof.SysOpsW.x_read_ok t ht s
  rw [h]; exact hs

set_option hygiene false in
macro_rules | `(tactic| sys_step) => `(tactic| (ev_head X_read; exact g_xRead64 _ ht))
set_option hygiene false in
macro_rules | `(tactic| sys_step) => `(tactic| (ev_head IsFeatureImplemented; exact g_of_ps (IsaWitness.Std.Cycle.Proof.ps_isFeatureImplemented _ _ _)))

set_option hygiene false in
macro_rules | `(tactic| sys_step) => `(tactic| (ev_head AArch64_DC; exact g_dcByVa hFp ha64 hDc _ _ _ _ (by decide) (by decide) (by decide) (by decide)))

theorem g_iteH {Pre Is Iw E : State → Prop} {α : Type} {c : Prop} [Decidable c] {a b : SailM α}
    (ha : c → G Pre Is Iw E a) (hb : ¬ c → G Pre Is Iw E b) : G Pre Is Iw E (if c then a else b) := by
  by_cases h : c
  · rw [if_pos h]; exact ha h
  · rw [if_neg h]; exact hb h

open Lean Elab Tactic in
/-- `sys_step` to a fixpoint over all goals, each step under its own heartbeat budget (55k, so failing
alternatives give up early); a goal no step applies to is left open. -/
elab "dc_steps" : tactic => do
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
            Core.withCurrHeartbeats (evalTactic (← `(tactic| sys_step)))
          pure true)
        (fun _ => do s.restore; pure false)
      if ok then
        progress := true
        out := out ++ (← getGoals)
      else
        out := out ++ [g]
    setGoals out
    if !progress then break

set_option hygiene false in
macro_rules | `(tactic| sys_step) => `(tactic| (ev_head AArch64_IC__1; exact g_icPoU hFp ha64 hDc _))

set_option hygiene false in
macro_rules | `(tactic| sys_step) => `(tactic| (sys_bind_head ArmFull.readReg; refine g_bind_same (g_of_ps (ps_readReg _)) (fun _ => ?_)))

/-- The leaf's `PSTATE` read at a strong (EL0) state: the continuation sees `v.EL = EL0`, so the EL1/EL2/EL3 arms
of the leaf are dead and are closed without being driven. -/
theorem g_readPSTATE_el0 {Is Iw E : State → Prop} {β : Type} {k : ProcState → SailM β}
    (h : ∀ v : ProcState, v.EL = EL0 → G (ExecInvW W sX) Is Iw E (k v)) :
    G (ExecInvW W sX) Is Iw E ((readReg Register.PSTATE : SailM ProcState) >>= k) := by
  intro s hs
  exact h _ (SysOpsW.el0_of_strong hs) s hs

set_option hygiene false in
macro_rules | `(tactic| sys_step) => `(tactic| (ev_head Bind.bind; refine g_readPSTATE_el0 (fun v hEL => ?_)))




-- `ite` in a leaf body, deciders cheapest first (profiled on DC CVAC): the EL test from `hEL`, a closed condition,
-- a Boolean-normalised condition; otherwise both arms are driven (`g_iteH`).
set_option maxHeartbeats 4000000 in
set_option hygiene false in
macro_rules | `(tactic| sys_step) => `(tactic| (ev_head ite; first
  | (refine g_ite_pos ?_ ?_; focus (simp only [hEL, EL0, EL1, EL2, EL3]; done))
  | (refine g_ite_neg ?_ ?_; focus (simp only [hEL, EL0, EL1, EL2, EL3]; done))
  | (refine g_ite_pos ?_ ?_; focus (sys_closed; decide))
  | (refine g_ite_neg ?_ ?_; focus (sys_closed; decide))
  | (refine g_ite_neg ?_ ?_; focus (simp only [Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true, Bool.false_or, Bool.or_false, Bool.true_or, Bool.or_true, Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false, not_false_eq_true, not_true_eq_false, Bool.not_eq_true, Bool.not_eq_false]; done))
  | (refine g_ite_pos ?_ ?_; focus (simp only [Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true, Bool.false_or, Bool.or_false, Bool.true_or, Bool.or_true, Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false, not_false_eq_true, not_true_eq_false, Bool.not_eq_true, Bool.not_eq_false]; done))
  | refine g_iteH (fun h => ?_) (fun h => ?_)))
set_option hygiene false in
macro_rules | `(tactic| sys_step) => `(tactic| sys_norm)

end

end IsaWitness.Std.Cycle.Proof.SysGen.DcVa
