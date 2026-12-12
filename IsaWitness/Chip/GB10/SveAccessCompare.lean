/- SPDX-License-Identifier: Apache-2.0 -/
module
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

private theorem el3_compare (x y : Prog) (s : State) :
    (checkVectorEL3 false x).run s = (checkVectorEL3 false y).run s ∨
    (checkVectorEL3 false x).run s = x.run (s) := by
  let t := s
  have terminal (x : Prog) : (checkVectorEL3 false x).run s =
      if hasEL3 s.regs && VectorEnable.el3Blocked false s.regs then
        if el3TrapUndefined s.regs then .error (.User (.Error_Undefined ())) s
        else (sveTrap EL3).run s
      else if hasEL3 s.regs && el3TrapEnabled s.regs then
        if el3TrapUndefined s.regs then .error (.User (.Error_Undefined ())) s else (fpTrap EL3).run s
      else x.run s := by
    simp only [checkVectorEL3, checkEL3, testRegs, Prog.run_test, vectorTrap, Prog.run_raise,
      Bool.false_eq_true, ite_false]
  rw [terminal x, terminal y]
  repeat' first | exact Or.inl rfl | split
  all_goals
    exact Or.inr rfl

private theorem el2_compare (x y : Prog) (s : State) :
    (checkVectorEL2 false x).run s = (checkVectorEL2 false y).run s ∨
    (checkVectorEL2 false x).run s = x.run (BtiStep.bumpsState (el2Sites s.regs) s) := by
  let t := BtiStep.bumpsState (el2Sites s.regs) s
  have terminal (x : Prog) : (checkVectorEL2 false x).run s =
      if active : el2At t.regs = true then
        if VectorEnable.el2Blocked false t.regs then (sveTrap EL2).run t
        else if el2TrapUsesFpen t.regs then
          if el2TrapFpenDisabled t.regs then (fpTrap EL2).run t
          else (checkVectorEL3 false x).run t
        else if el2TrapTfp t.regs then (fpTrap EL2).run t
        else (checkVectorEL3 false x).run t
      else (checkVectorEL3 false x).run t := by
    simp only [checkVectorEL2, askEL2_run, t, BtiStep.bumpsState_regs, dite_eq_ite]
    by_cases e : el2At s.regs = true <;> simp only [e, ite_eq_left, testRegs, Prog.run_test, vectorTrap,
      Bool.false_eq_true, ite_false, BtiStep.bumpsState_regs]
  rw [terminal x, terminal y]
  repeat' first | exact Or.inl rfl | split
  all_goals
    exact el3_compare x y t

theorem sve_compare (x y : Prog) (s : State) (matched : MatchesChipFull gb10 s.regs) :
    (checkSVE x).run s = (checkSVE y).run s ∨
    (checkSVE x).run s = x.run (BtiStep.bumpsState (el2Sites (BtiStep.bumpsState (hostSites s.regs) (bumpState 1710 s)).regs)
        (BtiStep.bumpsState (hostSites s.regs) (bumpState 1710 s))) := by
  let before := bumpState 1710 s
  let t := BtiStep.bumpsState (hostSites s.regs) before
  have noSme : featureAt s.regs .FEAT_SME = false :=
    featureAt_of_commonFeature (matchesChip_of_full matched) (by decide)
  have terminal (x : Prog) : (checkSVE x).run s =
      if hostAt t.regs then (checkVectorEL2 false x).run t
      else if VectorEnable.el1Blocked false t.regs then (sveTrap EL1).run t
      else if el1FpenDisabled t.regs then (fpTrap EL1).run t
      else (checkVectorEL2 false x).run t := by
    simp only [checkSVE, streaming, noSme, Bool.false_and, checkVectorMode, testRegs, Prog.run_test,
      Prog.run_bump, askHost_run, bump_regs, t, before, BtiStep.bumpsState_regs, vectorTrap, Bool.false_eq_true, ite_false]
    by_cases h : hostAt s.regs = true <;>
      simp only [h, ite_true, Bool.false_eq_true, ite_false, Prog.run_test, BtiStep.bumpsState_regs, bump_regs]
  rw [terminal x, terminal y]
  repeat' first | exact Or.inl rfl | split
  all_goals
    exact el2_compare x y t

end IsaWitness.Chip.GB10
end
