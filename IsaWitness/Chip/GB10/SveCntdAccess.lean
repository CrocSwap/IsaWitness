/- SPDX-License-Identifier: Apache-2.0 -/
module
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

abbrev CntdSupportsEl (s : State) (el : BitVec 2) :=
  el = EL1 ∨ (el = EL2 ∧ el2At s.regs = true) ∨ el = EL3

/-- The exact GB10 SVE access check either allows the GPR write, raises
Undefined, or reaches a vector or FP trap with unchanged input registers. -/
inductive CntdAccessPath (s : State) (next : Prog)
    (result : EStateM.Result (Sail.Error exception) State Unit) : Prop where
  | normal (t : State) (same : t.regs = s.regs) (ran : result = next.run t)
  | undef (t : State) (same : t.regs = s.regs) (ran : result = .error (.User (.Error_Undefined ())) t)
  | vector (t : State) (same : t.regs = s.regs) (level : BitVec 2)
      (supported : CntdSupportsEl t level) (ran : result = (sveTrap level).run t)
  | fp (t : State) (same : t.regs = s.regs) (level : BitVec 2)
      (supported : CntdSupportsEl t level) (ran : result = (fpTrap level).run t)

theorem CntdAccessPath.transfer {s t : State} {next : Prog}
    {before after : EStateM.Result (Sail.Error exception) State Unit}
    (same : t.regs = s.regs) (eq : before = after)
    (path : CntdAccessPath t next after) : CntdAccessPath s next before := by
  cases path with
  | normal u h ran => exact .normal u (h.trans same) (eq.trans ran)
  | undef u h ran => exact .undef u (h.trans same) (eq.trans ran)
  | vector u h level possible ran => exact .vector u (h.trans same) level possible (eq.trans ran)
  | fp u h level possible ran => exact .fp u (h.trans same) level possible (eq.trans ran)

private theorem cntd_el3_path (x : Forms.Sve.Cntd.Fields) (s : State)
    : CntdAccessPath s (finish x.imm4 x.pattern x.rd)
      ((checkVectorEL3 false (finish x.imm4 x.pattern x.rd)).run s) := by
  let action := checkVectorEL3 false (finish x.imm4 x.pattern x.rd)
  have terminal : action.run s =
      if hasEL3 s.regs && VectorEnable.el3Blocked false s.regs then
        if el3TrapUndefined s.regs then .error (.User (.Error_Undefined ())) s
        else (sveTrap EL3).run s
      else if hasEL3 s.regs && el3TrapEnabled s.regs then
        if el3TrapUndefined s.regs then .error (.User (.Error_Undefined ())) s else (fpTrap EL3).run s
      else (finish x.imm4 x.pattern x.rd).run s := by
    simp only [action, checkVectorEL3, checkEL3, testRegs, Prog.run_test, vectorTrap, Prog.run_raise,
      Bool.false_eq_true, ite_false]
  change CntdAccessPath s (finish x.imm4 x.pattern x.rd) (action.run s)
  split at terminal
  · split at terminal
    · exact .undef s rfl terminal
    · exact .vector s rfl EL3 (.inr (.inr rfl)) terminal
  · split at terminal
    · split at terminal
      · exact .undef s rfl terminal
      · exact .fp s rfl EL3 (.inr (.inr rfl)) terminal
    · exact .normal s rfl terminal

private theorem cntd_el2_path (x : Forms.Sve.Cntd.Fields) (s : State)
    : CntdAccessPath s (finish x.imm4 x.pattern x.rd)
      ((checkVectorEL2 false (finish x.imm4 x.pattern x.rd)).run s) := by
  let action := checkVectorEL2 false (finish x.imm4 x.pattern x.rd)
  let t := BtiStep.bumpsState (el2Sites s.regs) s
  have same : t.regs = s.regs := BtiStep.bumpsState_regs _ _
  have tail := cntd_el3_path x t
  have terminal : action.run s =
      if active : el2At t.regs = true then
        if VectorEnable.el2Blocked false t.regs then (sveTrap EL2).run t
        else if el2TrapUsesFpen t.regs then
          if el2TrapFpenDisabled t.regs then (fpTrap EL2).run t
          else (checkVectorEL3 false (finish x.imm4 x.pattern x.rd)).run t
        else if el2TrapTfp t.regs then (fpTrap EL2).run t
        else (checkVectorEL3 false (finish x.imm4 x.pattern x.rd)).run t
      else (checkVectorEL3 false (finish x.imm4 x.pattern x.rd)).run t := by
    simp only [action, checkVectorEL2, askEL2_run, t, BtiStep.bumpsState_regs, dite_eq_ite]
    by_cases e : el2At s.regs = true <;> simp only [e, ite_eq_left, ite_eq_right, testRegs, Prog.run_test, vectorTrap,
      Bool.false_eq_true, ite_false, BtiStep.bumpsState_regs]
  change CntdAccessPath s (finish x.imm4 x.pattern x.rd) (action.run s)
  split at terminal
  · rename_i enabled
    have possible : CntdSupportsEl t EL2 := .inr (.inl ⟨rfl, enabled⟩)
    split at terminal
    · exact .vector t same EL2 possible terminal
    · split at terminal <;> split at terminal
      · exact .fp t same EL2 possible terminal
      · exact tail.transfer same terminal
      · exact .fp t same EL2 possible terminal
      · exact tail.transfer same terminal
  · exact tail.transfer same terminal

theorem cntd_access_path (x : Forms.Sve.Cntd.Fields) (s : State)
    (matched : MatchesChipFull gb10 s.regs) : CntdAccessPath s (finish x.imm4 x.pattern x.rd)
      ((checkSVE (finish x.imm4 x.pattern x.rd)).run s) := by
  let action := checkSVE (finish x.imm4 x.pattern x.rd)
  let before := bumpState 1710 s
  let t := BtiStep.bumpsState (hostSites s.regs) before
  have noSme : featureAt s.regs .FEAT_SME = false :=
    featureAt_of_commonFeature (matchesChip_of_full matched) (by decide)
  have same : t.regs = s.regs := BtiStep.bumpsState_regs _ _
  have tail := cntd_el2_path x t
  have terminal : action.run s =
      if hostAt t.regs then (checkVectorEL2 false (finish x.imm4 x.pattern x.rd)).run t
      else if VectorEnable.el1Blocked false t.regs then (sveTrap EL1).run t
      else if el1FpenDisabled t.regs then (fpTrap EL1).run t
      else (checkVectorEL2 false (finish x.imm4 x.pattern x.rd)).run t := by
    simp only [action, checkSVE, streaming, noSme, Bool.false_and, checkVectorMode, testRegs, Prog.run_test,
      Prog.run_bump, askHost_run, bump_regs, t, before, BtiStep.bumpsState_regs, vectorTrap, Bool.false_eq_true, ite_false]
    by_cases h : hostAt s.regs = true <;>
      simp only [h, ite_true, Bool.false_eq_true, ite_false, Prog.run_test, BtiStep.bumpsState_regs, bump_regs]
  change CntdAccessPath s (finish x.imm4 x.pattern x.rd) (action.run s)
  split at terminal
  · exact tail.transfer same terminal
  · split at terminal
    · exact .vector t same EL1 (.inl rfl) terminal
    · split at terminal
      · exact .fp t same EL1 (.inl rfl) terminal
      · exact tail.transfer same terminal

end IsaWitness.Chip.GB10
end
