/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Chip.GB10.SveExactPath
public import IsaWitness.Chip.GB10.SveCntdAccess
public import IsaWitness.Std.Forms.Sve.Cntd
public import IsaWitness.Std.Arch.Kit.SveAccess.Entry
public import IsaWitness.Chip.GB10.Discharge
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Kit.SimdLengthQuery
import all IsaWitness.Std.Kit.GprResult
import all IsaWitness.Std.Model.Regime

public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Chip
open IsaWitness.Std.SveAccess IsaWitness.Std.SveCount IsaWitness.Std.SimdAccess IsaWitness.Std.SimdLength IsaWitness.Std.Regime
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1800000

inductive SveAccessEventPath (s : State) (next : Prog)
    (result : EStateM.Result (Sail.Error exception) State Unit) : Prop where
  | normal (t : State) (same : t.regs = s.regs) (logEq : t.events = s.events) (ran : result = next.run t)
  | undef (t : State) (same : t.regs = s.regs) (logEq : t.events = s.events) (ran : result = .error (.User (.Error_Undefined ())) t)
  | vector (t : State) (same : t.regs = s.regs) (logEq : t.events = s.events) (level : BitVec 2)
      (supported : CntdSupportsEl t level) (ran : result = (sveTrap level).run t)
  | fp (t : State) (same : t.regs = s.regs) (logEq : t.events = s.events) (level : BitVec 2)
      (supported : CntdSupportsEl t level) (ran : result = (fpTrap level).run t)

theorem SveAccessEventPath.transfer {s t : State} {next : Prog}
    {before after : EStateM.Result (Sail.Error exception) State Unit}
    (same : t.regs = s.regs) (logEq : t.events = s.events) (eq : before = after)
    (path : SveAccessEventPath t next after) : SveAccessEventPath s next before := by
  cases path with
  | normal u h m ran => exact .normal u (h.trans same) (m.trans logEq) (eq.trans ran)
  | undef u h m ran => exact .undef u (h.trans same) (m.trans logEq) (eq.trans ran)
  | vector u h m level possible ran => exact .vector u (h.trans same) (m.trans logEq) level possible (eq.trans ran)
  | fp u h m level possible ran => exact .fp u (h.trans same) (m.trans logEq) level possible (eq.trans ran)

private theorem sve_event_el3_path (x : Prog) (s : State)
    : SveAccessEventPath s x
      ((checkVectorEL3 false x).run s) := by
  let action := checkVectorEL3 false x
  have terminal : action.run s =
      if hasEL3 s.regs && VectorEnable.el3Blocked false s.regs then
        if el3TrapUndefined s.regs then .error (.User (.Error_Undefined ())) s
        else (sveTrap EL3).run s
      else if hasEL3 s.regs && el3TrapEnabled s.regs then
        if el3TrapUndefined s.regs then .error (.User (.Error_Undefined ())) s else (fpTrap EL3).run s
      else x.run s := by
    simp only [action, checkVectorEL3, checkEL3, testRegs, Prog.run_test, vectorTrap, Prog.run_raise,
      Bool.false_eq_true, ite_false]
  change SveAccessEventPath s x (action.run s)
  split at terminal
  · split at terminal
    · exact .undef s rfl rfl terminal
    · exact .vector s rfl rfl EL3 (.inr (.inr rfl)) terminal
  · split at terminal
    · split at terminal
      · exact .undef s rfl rfl terminal
      · exact .fp s rfl rfl EL3 (.inr (.inr rfl)) terminal
    · exact .normal s rfl rfl terminal

private theorem sve_event_el2_path (x : Prog) (s : State)
    : SveAccessEventPath s x
      ((checkVectorEL2 false x).run s) := by
  let action := checkVectorEL2 false x
  let t := BtiStep.bumpsState (el2Sites s.regs) s
  have same : t.regs = s.regs := BtiStep.bumpsState_regs _ _
  have logEq : t.events = s.events := (frame (el2Sites s.regs) s).2.1
  have tail := sve_event_el3_path x t
  have terminal : action.run s =
      if active : el2At t.regs = true then
        if VectorEnable.el2Blocked false t.regs then (sveTrap EL2).run t
        else if el2TrapUsesFpen t.regs then
          if el2TrapFpenDisabled t.regs then (fpTrap EL2).run t
          else (checkVectorEL3 false x).run t
        else if el2TrapTfp t.regs then (fpTrap EL2).run t
        else (checkVectorEL3 false x).run t
      else (checkVectorEL3 false x).run t := by
    simp only [action, checkVectorEL2, askEL2_run, t, BtiStep.bumpsState_regs, dite_eq_ite]
    by_cases e : el2At s.regs = true <;> simp only [e, ite_eq_left, ite_eq_right, testRegs, Prog.run_test, vectorTrap,
      Bool.false_eq_true, ite_false, BtiStep.bumpsState_regs]
  change SveAccessEventPath s x (action.run s)
  split at terminal
  · rename_i enabled
    have possible : CntdSupportsEl t EL2 := .inr (.inl ⟨rfl, enabled⟩)
    split at terminal
    · exact .vector t same logEq EL2 possible terminal
    · split at terminal <;> split at terminal
      · exact .fp t same logEq EL2 possible terminal
      · exact tail.transfer same logEq terminal
      · exact .fp t same logEq EL2 possible terminal
      · exact tail.transfer same logEq terminal
  · exact tail.transfer same logEq terminal

theorem sve_event_access_path (x : Prog) (s : State)
    (matched : MatchesChipFull gb10 s.regs) : SveAccessEventPath s x
      ((checkSVE x).run s) := by
  let action := checkSVE x
  let before := bumpState 1710 s
  let t := BtiStep.bumpsState (hostSites s.regs) before
  have noSme : featureAt s.regs .FEAT_SME = false :=
    featureAt_of_commonFeature (matchesChip_of_full matched) (by decide)
  have same : t.regs = s.regs := BtiStep.bumpsState_regs _ _
  have logEq : t.events = s.events := (frame (hostSites s.regs) before).2.1
  have tail := sve_event_el2_path x t
  have terminal : action.run s =
      if hostAt t.regs then (checkVectorEL2 false x).run t
      else if VectorEnable.el1Blocked false t.regs then (sveTrap EL1).run t
      else if el1FpenDisabled t.regs then (fpTrap EL1).run t
      else (checkVectorEL2 false x).run t := by
    simp only [action, checkSVE, streaming, noSme, Bool.false_and, checkVectorMode, testRegs, Prog.run_test,
      Prog.run_bump, askHost_run, bump_regs, t, before, BtiStep.bumpsState_regs, vectorTrap, Bool.false_eq_true, ite_false]
    by_cases h : hostAt s.regs = true <;>
      simp only [h, ite_true, Bool.false_eq_true, ite_false, Prog.run_test, BtiStep.bumpsState_regs, bump_regs]
  change SveAccessEventPath s x (action.run s)
  split at terminal
  · exact tail.transfer same logEq terminal
  · split at terminal
    · exact .vector t same logEq EL1 (.inl rfl) terminal
    · split at terminal
      · exact .fp t same logEq EL1 (.inl rfl) terminal
      · exact tail.transfer same logEq terminal

end IsaWitness.Chip.GB10
end
