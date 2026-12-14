/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SveV1.P.Access

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
namespace IsaWitness.Std.SveV1
open SimdAccess SimdLength Regime
open IsaWitness.ModelIface.Decode.FormsStep.SveAccessCheck
variable [hGpr : IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts]
variable [hReg : IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts]
variable [hRun : IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part0]
variable [hSimd : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
variable [hAe : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
variable [hEnd : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
variable [hBti : IsaWitness.ModelIface.ModelFacts.Model.BtiStep.Facts]
variable [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
variable [hTrap : IsaWitness.ModelIface.ModelFacts.Kit.SveAccess.Trap.Facts]
variable [hLen : IsaWitness.ModelIface.ModelFacts.Kit.SimdLengthQuery.Facts]
variable [hGprRes : IsaWitness.ModelIface.ModelFacts.Kit.GprResult.Facts]
variable [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]

variable [hProg : IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1]

abbrev SupportsEl (s : State) (el : BitVec 2) :=
  el = EL1 ∨ (el = EL2 ∧ el2At s.regs = true) ∨ el = EL3

/-- The exact GB10 SVE access check either allows the continuation, raises
Undefined, or reaches a vector or FP trap with unchanged input registers. -/
inductive AccessPath (s : State) (next : Prog)
    (result : EStateM.Result (Sail.Error exception) State Unit) : Prop where
  | normal (t : State) (same : t.regs = s.regs) (ran : result = next.run t)
  | undef (t : State) (same : t.regs = s.regs) (ran : result = .error (.User
      (.Error_Undefined ())) t)
  | vector (t : State) (same : t.regs = s.regs) (level : BitVec 2)
      (supported : SupportsEl t level) (ran : result = (sveTrap level).run t)
  | fp (t : State) (same : t.regs = s.regs) (level : BitVec 2)
      (supported : SupportsEl t level) (ran : result = (fpTrap level).run t)

theorem AccessPath.transfer {s t : State} {next : Prog}
    {before after : EStateM.Result (Sail.Error exception) State Unit}
    (same : t.regs = s.regs) (eq : before = after)
    (path : AccessPath t next after) : AccessPath s next before := by
  cases path with
  | normal u h ran => exact .normal u (h.trans same) (eq.trans ran)
  | undef u h ran => exact .undef u (h.trans same) (eq.trans ran)
  | vector u h level possible ran => exact .vector u (h.trans same) level possible (eq.trans ran)
  | fp u h level possible ran => exact .fp u (h.trans same) level possible (eq.trans ran)

/-- The guard only advances the nondeterministic draw cursor before the selected arm. -/
def GateFrame (s t : State) : Prop :=
  t.regs = s.regs ∧ t.mem = s.mem ∧ t.tags = s.tags ∧ t.events = s.events

theorem GateFrame.refl (s : State) : GateFrame s s := ⟨rfl, rfl, rfl, rfl⟩

theorem GateFrame.trans {s t u : State} (a : GateFrame s t) (b : GateFrame t u) :
    GateFrame s u :=
  ⟨b.1.trans a.1, b.2.1.trans a.2.1, b.2.2.1.trans a.2.2.1, b.2.2.2.trans a.2.2.2⟩

theorem GateFrame.bumps (ks : List Nat) (s : State) :
    GateFrame s (BtiStep.bumpsState ks s) := by
  induction ks generalizing s with
  | nil => exact .refl s
  | cons k ks ih =>
    exact trans (t := bumpState k s) ⟨rfl, rfl, rfl, rfl⟩ (ih _)

inductive FramedAccessPath (s : State) (next : Prog)
    (result : EStateM.Result (Sail.Error exception) State Unit) : Prop where
  | normal (t : State) (same : GateFrame s t) (ran : result = next.run t)
  | undef (t : State) (same : GateFrame s t) (ran : result = .error (.User
      (.Error_Undefined ())) t)
  | vector (t : State) (same : GateFrame s t) (level : BitVec 2)
      (supported : SupportsEl t level) (ran : result = (sveTrap level).run t)
  | fp (t : State) (same : GateFrame s t) (level : BitVec 2)
      (supported : SupportsEl t level) (ran : result = (fpTrap level).run t)

theorem FramedAccessPath.transfer {s t : State} {next : Prog}
    {before after : EStateM.Result (Sail.Error exception) State Unit}
    (same : GateFrame s t) (eq : before = after)
    (path : FramedAccessPath t next after) : FramedAccessPath s next before := by
  cases path with
  | normal u h ran => exact .normal u (same.trans h) (eq.trans ran)
  | undef u h ran => exact .undef u (same.trans h) (eq.trans ran)
  | vector u h level possible ran => exact .vector u (same.trans h) level possible (eq.trans ran)
  | fp u h level possible ran => exact .fp u (same.trans h) level possible (eq.trans ran)

private theorem sve_prog_el3_path (x : Prog) (s : State)
    : FramedAccessPath s x
      ((checkVectorEL3 false x).run s) := by
  let action := checkVectorEL3 false x
  have terminal : action.run s =
      if hasEL3 s.regs && VectorEnable.el3Blocked false s.regs then
        if el3TrapUndefined s.regs then .error (.User (.Error_Undefined ())) s
        else (sveTrap EL3).run s
      else if hasEL3 s.regs && el3TrapEnabled s.regs then
        if el3TrapUndefined s.regs then .error (.User (.Error_Undefined ())) s else (fpTrap
            EL3).run s
      else x.run s := by
    simp only [action, checkVectorEL3, checkEL3, testRegs, hProg.run_test, vectorTrap,
        hProg.run_raise,
      Bool.false_eq_true, ite_false]
  change FramedAccessPath s x (action.run s)
  split at terminal
  · split at terminal
    · exact .undef s (.refl s) terminal
    · exact .vector s (.refl s) EL3 (.inr (.inr rfl)) terminal
  · split at terminal
    · split at terminal
      · exact .undef s (.refl s) terminal
      · exact .fp s (.refl s) EL3 (.inr (.inr rfl)) terminal
    · exact .normal s (.refl s) terminal

private theorem sve_prog_el2_path (x : Prog) (s : State)
    : FramedAccessPath s x
      ((checkVectorEL2 false x).run s) := by
  let action := checkVectorEL2 false x
  let t := BtiStep.bumpsState (el2Sites s.regs) s
  have same : GateFrame s t := .bumps _ _
  have tail := sve_prog_el3_path x t
  have terminal : action.run s =
      if active : el2At t.regs = true then
        if VectorEnable.el2Blocked false t.regs then (sveTrap EL2).run t
        else if el2TrapUsesFpen t.regs then
          if el2TrapFpenDisabled t.regs then (fpTrap EL2).run t
          else (checkVectorEL3 false x).run t
        else if el2TrapTfp t.regs then (fpTrap EL2).run t
        else (checkVectorEL3 false x).run t
      else (checkVectorEL3 false x).run t := by
    simp only [action, checkVectorEL2, hSimd.askEL2_run, t, hBti.bumpsState_regs, dite_eq_ite]
    by_cases e : el2At s.regs = true <;> simp only [e, ite_eq_left, testRegs,
        hProg.run_test, vectorTrap,
      Bool.false_eq_true, ite_false, hBti.bumpsState_regs]
  change FramedAccessPath s x (action.run s)
  split at terminal
  · rename_i enabled
    have possible : SupportsEl t EL2 := .inr (.inl ⟨rfl, enabled⟩)
    split at terminal
    · exact .vector t same EL2 possible terminal
    · split at terminal <;> split at terminal
      · exact .fp t same EL2 possible terminal
      · exact tail.transfer same terminal
      · exact .fp t same EL2 possible terminal
      · exact tail.transfer same terminal
  · exact tail.transfer same terminal

theorem framedAccessPath (x : Prog) (s : State)
    (noSme : featureAt s.regs .FEAT_SME = false) : FramedAccessPath s x
      ((checkSVE x).run s) := by
  let action := checkSVE x
  let before := bumpState 1710 s
  let t := BtiStep.bumpsState (hostSites s.regs) before
  have same : GateFrame s t :=
    GateFrame.trans (t := before) ⟨rfl, rfl, rfl, rfl⟩ (.bumps _ _)
  have tail := sve_prog_el2_path x t
  have terminal : action.run s =
      if hostAt t.regs then (checkVectorEL2 false x).run t
      else if VectorEnable.el1Blocked false t.regs then (sveTrap EL1).run t
      else if el1FpenDisabled t.regs then (fpTrap EL1).run t
      else (checkVectorEL2 false x).run t := by
    simp only [action, checkSVE, streaming, noSme, Bool.false_and, checkVectorMode,
        testRegs, hProg.run_test,
      hProg.run_bump, hSimd.askHost_run, hReg.bump_regs, t, before, hBti.bumpsState_regs,
          vectorTrap, Bool.false_eq_true, ite_false]
    by_cases h : hostAt s.regs = true <;>
      simp only [h, ite_true, Bool.false_eq_true, ite_false, hProg.run_test,
          hBti.bumpsState_regs, hReg.bump_regs]
  change FramedAccessPath s x (action.run s)
  split at terminal
  · exact tail.transfer same terminal
  · split at terminal
    · exact .vector t same EL1 (.inl rfl) terminal
    · split at terminal
      · exact .fp t same EL1 (.inl rfl) terminal
      · exact tail.transfer same terminal

theorem sve_prog_access_path (x : Prog) (s : State)
    (noSme : featureAt s.regs .FEAT_SME = false) : AccessPath s x
      ((checkSVE x).run s) := by
  cases framedAccessPath x s noSme with
  | normal t same eq => exact .normal t same.1 eq
  | undef t same eq => exact .undef t same.1 eq
  | vector t same el pos eq => exact .vector t same.1 el pos eq
  | fp t same el pos eq => exact .fp t same.1 el pos eq

end IsaWitness.Std.SveV1
