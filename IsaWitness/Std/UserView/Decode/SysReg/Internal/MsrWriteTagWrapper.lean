/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Decode.SysReg.Internal.MsrWriteTagPrefix
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.MsrWriteTagPrefix
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.MsrWriteResultTags
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemEl0UndefinedWrite02
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.MsrNoMeTactic
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.MsrNoMeHelpers
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.MsrNoMeSeg67
import all IsaWitness.Std.UserView.Decode.Forms.Internal.ResetSelectors
import Lean

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Exception IsaWitness.Std.Regime
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Forms.System IsaWitness.Std.UserView.Decode
namespace IsaWitness.Std.UserView.Decode.MsrWriteTags
open MsrTags IsaWitness.Std.SysTable
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000

open Lean Elab Tactic Meta in
elab "msr_tag_step " route:tacticSeq : tactic => withMainContext do
  let g ← getMainGoal
  let goal := (← instantiateMVars (← g.getType)).consumeMData
  let app := goal.getAppArgs
  let tag := goal.getAppFn
  let p := app.back!.consumeMData
  let head := p.getAppFn.consumeMData
  let pre := tag.isConstOf ``TaggedPrefix
  let frame := tag.isConstOf ``KeepsSysWritePres
  let post := tag.isConstOf ``MsrTags.Early
  if let .letE _ ty _ _ _ := p then
    if ty.isForall then return ← evalTactic (← `(tactic| ev_jp))
    return ← wrapperValueLet g goal p
  if head.isLambda then return ← evalTactic (← `(tactic| ev_beta))
  if head.isFVar then return ← evalTactic (← `(tactic| ev_hyp))
  let some n := head.constName? | failure
  let a := p.getAppArgs
  if pre || frame || post then
    let ruleArgs := if post then #[app[0]!] else app.extract 0 2
    if n == ``Bind.bind then
      let x := a[a.size-2]!.consumeMData
      if pre && [``liftM,``MonadLiftT.monadLift,``MonadLift.monadLift].contains (x.getAppFn.constName?.getD .anonymous) then
        if x.getAppArgs.back!.consumeMData.getAppFn.isConstOf ``AArch64_AutoGen_SysRegWrite then
          return ← evalTactic route
      let pf := if pre then ``prefixTagBind else if frame then ``kswp_bind else ``MsrTags.earlyBind
      return ← applyWrapperRule g pf (ruleArgs ++ #[a[2]!,a[3]!,x,a.back!]) [0,1]
    if n == ``ite then
      let pf := if pre then ``prefixTagIte else if frame then ``kswp_ite else ``MsrTags.earlyIte
      return ← applyWrapperRule g pf (app.pop ++ a.extract 1 5) [1,1]
    if n == ``Pure.pure && frame then return ← applyWrapperRule g ``kswp_pure (app.pop.push a.back!) []
    if n == ``Pure.pure && post then return ← applyWrapperRule g ``MsrTags.earlyPure (app.pop.push a.back!) []
    if n.getString!.contains "match" || n.getString! == "casesOn" || n.getString! == "rec" then
      return ← evalTactic (← `(tactic| first | ev_cases | ev_casesOn))
    if pre then return ← applyWrapperRule g ``prefixTagDone app [0]
    if post then
      if n == ``ArmFull.SailME.throw || n == ``PreSail.PreSailME.throw then return ← evalTactic (← `(tactic| exact MsrTags.earlyThrow _))
      if n == ``ArmFull.sailThrow then return ← evalTactic (← `(tactic| exact MsrTags.earlyUser _ trivial))
      if [``liftM,``MonadLiftT.monadLift,``MonadLift.monadLift].contains n then
        return ← applyWrapperRule g ``MsrTags.liftEarly (app.pop.push a.back!) [0]
    if frame then return ← evalTactic (← `(tactic| msr_tag_pres_step))
  if tag.isConstOf ``MsrTags.Body then
    if n == ``ArmFull.Functions.TakeReset || n == ``ArmFull.Functions.CheckOSUnlockCatch then failure
    return ← evalTactic (← `(tactic| tag_step))
  if tag.isConstOf ``KeepsSysEl0MERead then return ← evalTactic (← `(tactic| ksmer_step_no_unfold))
  if tag.isConstOf ``KeepsSysEl0Read then return ← evalTactic (← `(tactic| first | exact ksr_currentSecurityState | exact ksr_getNumEventCounters | ksr_step_no_unfold))
  if tag.isConstOf ``KeepsEl0User then
    if n == ``TakeReset || n == ``CheckOSUnlockCatch then failure
    return ← evalTactic (← `(tactic| first | ku_step_no_unfold | ku_leaf))
  if tag.isConstOf ``KeepsEl0Read then return ← evalTactic (← `(tactic| kr_step_no_unfold))
  evalTactic (← `(tactic| first | ev_cases | ev_casesOn))

private theorem oslarTags (t : BitVec 5) (s : State) (I : State → Prop) (ctx : Inputs t I) (live : I s) :
    Checked (fun _ => True) (AArch64_SysRegWrite 2 0 1 0 4 t.toNat s) := by
  have hauto : ∀ el u, u.regs.PSTATE.EL = 0#2 →
      AArch64_AutoGen_SysRegWrite el 2#2 0#3 1#4 4#3 0#4 t.toNat u =
        .error (.User (.Error_Undefined ())) u := by
    intro el u hel
    unfold AArch64_AutoGen_SysRegWrite
    have hs0 : AArch64_AutoGen_SysRegWrite__seg0 el 2#2 0#3 1#4 4#3 0#4 t.toNat u =
        .error (.User (.Error_Undefined ())) u := by
      unfold AArch64_AutoGen_SysRegWrite__seg0
      have hleaf := SystemEl0Undefined.OSLAR_EL1_SysRegWrite_749a6107662da2a0_el0 el 2#2 0#3 1#4 4#3 0#4 t.toNat u hel
      simp (config := {decide := true}) only [Bool.false_eq_true, ite_false, ite_true]
      simp only [bind, EStateM.bind, pure, EStateM.pure, hleaf]
    simp only [bind, EStateM.bind, hs0]
  have hauto_err : ∀ el (f : Unit → SailME Unit Unit), TaggedPrefix t I
      ((liftM (AArch64_AutoGen_SysRegWrite el (integer_subrange 2 1 0) (integer_subrange 0 2 0)
        (integer_subrange 1 3 0) (integer_subrange 4 2 0) (integer_subrange 0 3 0) t.toNat) : SailME Unit Unit) >>= f) := by
    intro el f s' ctx' hr'
    have hctx' := (ctx' s' hr').1
    have h1 : integer_subrange 2 1 0 = 2#2 := rfl
    have h2 : integer_subrange 0 2 0 = 0#3 := rfl
    have h3 : integer_subrange 1 3 0 = 1#4 := rfl
    have h4 : integer_subrange 4 2 0 = 4#3 := rfl
    have h5 : integer_subrange 0 3 0 = 0#4 := rfl
    simp only [h1, h2, h3, h4, h5, liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.mk,
      Functor.map, EStateM.map, bind, ExceptT.bind, ExceptT.bindCont, EStateM.bind, pure, EStateM.pure,
      hauto el s' hctx'.el0]
    trivial
  unfold AArch64_SysRegWrite
  refine runTagPrefix t s I ctx live ?_
  have ht0 : (0 : Int) ≤ t.toNat := by omega
  have ht31 : (t.toNat : Int) ≤ 31 := by omega
  repeat' msr_tag_step (exact hauto_err _ _)

theorem sysRegWrite_tags (op0 op1 crn crm op2 : Int) (t : BitVec 5) (s : State)
    (hop0 : op0 = 2 ∨ op0 = 3)
    (I : State → Prop) (ctx : Inputs t I) (live : I s)
    (user : Debug.UserCtx s) :
    Checked (fun _ => True) (AArch64_SysRegWrite op0 op1 crn crm op2 t.toNat s) := by
  by_cases hreset : op0 = 3 ∧ crn = 12 ∧ (op1 = 0 ∨ op1 = 4 ∨ op1 = 6) ∧ op2 = 2 ∧ crm = 0
  · rcases hreset with ⟨rfl, rfl, hop1, rfl, rfl⟩
    rw [sysRegWrite_resetSelectors_el0 op1 t s user hop1]
    trivial
  by_cases hoslar : op0 = 2 ∧ op1 = 0 ∧ crn = 1 ∧ crm = 0 ∧ op2 = 4
  · rcases hoslar with ⟨rfl, rfl, rfl, rfl, rfl⟩
    exact oslarTags t s I ctx live
  have hnot_reset_b : ∀ x : BitVec 64,
      ((((((op0 == 3) && ((crn == (BitVec.toNat 0xC#4)) : Bool)) && (((op1 == 6) || (op1 == 4)) || (op1 == 0))) && (op2 == 2)) && (crm == 0)) && ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access x 1)])) == 1#1)) = false := by
    intro x
    cases htrue : ((((((op0 == 3) && ((crn == (BitVec.toNat 0xC#4)) : Bool)) && (((op1 == 6) || (op1 == 4)) || (op1 == 0))) && (op2 == 2)) && (crm == 0)) && ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access x 1)])) == 1#1)) with
    | false => rfl
    | true =>
      exfalso
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at htrue
      rcases htrue with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, _⟩
      have h2' : crn = 12 := by simpa using h2
      have h3' : op1 = 0 ∨ op1 = 4 ∨ op1 = 6 := by
        rcases h3 with (h6 | h4') | h0
        · exact Or.inr (Or.inr h6)
        · exact Or.inr (Or.inl h4')
        · exact Or.inl h0
      exact hreset ⟨h1, h2', h3', h4, h5⟩
  have hnot_oslar_b :
      ((((((crm == 0) && (crn == 1)) && (op0 == 2)) && (op1 == 0)) && (op2 == 4)) : Bool) = false := by
    cases htrue : (((((crm == 0) && (crn == 1)) && (op0 == 2)) && (op1 == 0)) && (op2 == 4)) with
    | false => rfl
    | true =>
      exfalso
      simp only [Bool.and_eq_true, beq_iff_eq] at htrue
      rcases htrue with ⟨⟨⟨⟨h5, h3⟩, h1⟩, h2⟩, h4⟩
      exact hoslar ⟨h1, h2, h3, h5, h4⟩
  have hop0_sub : integer_subrange op0 1 0 = 2#2 ∨ integer_subrange op0 1 0 = 3#2 := by
    rcases hop0 with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have ht0 : (0 : Int) ≤ t.toNat := by omega
  have ht31 : (t.toNat : Int) ≤ 31 := by omega
  unfold AArch64_SysRegWrite
  refine runTagPrefix t s I ctx live ?_
  repeat' msr_tag_step (refine prefixTagRaw t I (kse_autoGen_sysRegWrite _ _ _ _ _ _ _ hop0_sub ht0 ht31) (fun _ => ?_))
  all_goals first
    | (exfalso; exact Bool.false_ne_true (hnot_oslar_b.symm.trans (by assumption)))
    | (exfalso; rename_i hbad; rw [hnot_reset_b] at hbad; exact Bool.false_ne_true hbad)


theorem msr_execute_tags (x : Msr.Fields) (s : State) (I : State → Prop) (ctx : Inputs x.rt I) (live : I s) (user : Debug.UserCtx s) :
    AvoidsSErrorAt (Msr.execute x) s ∧ NoSee (Msr.execute x s) := by
  apply tags_of_checked
  have bound : ((2 + x.o0.toNat : Nat) : Int) = 2 ∨ ((2 + x.o0.toNat : Nat) : Int) = 3 := by
    have h := x.o0.isLt
    omega
  exact sysRegWrite_tags _ _ _ _ _ x.rt s bound I ctx live user

end IsaWitness.Std.UserView.Decode.MsrWriteTags
end
