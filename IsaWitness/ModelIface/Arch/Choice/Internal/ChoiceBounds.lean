/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.FieldRun

public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! The range endpoints used by the debug callers of
`ConstrainUnpredictableInteger`. The model validates the resource counts
before returning them to the affected callers. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std

namespace IsaWitness.Std.Census
set_option autoImplicit false

private theorem assertSuccess {p : Bool} {msg : String} {s t : State} {v : Unit}
    (h : ArmFull.assert p msg s = .ok v t) : p = true ∧ s = t := by
  cases p
  · simp [ArmFull.assert, PreSail.assert, throw, throwThe, MonadExceptOf.throw, EStateM.throw] at h
  · simpa [ArmFull.assert, PreSail.assert, pure, EStateM.pure] using h

omit hMF in
private def contextValid (breakpoints : Int) : SailM Bool := do
  let c ← readReg Register.__num_ctx_breakpoints
  if decide (1 ≤ c) then do
    let d ← readReg Register.__num_ctx_breakpoints
    pure (decide (d ≤ breakpoints))
  else pure false

private theorem contextChecked (breakpoints : Int) (s t : State)
    (run : (contextValid breakpoints >>= fun valid =>
        ArmFull.assert valid "sail-inputs/29-armcert-c27c.sail:70.76-70.77") s = .ok () t) :
    s = t ∧ 1 ≤ Register.__num_ctx_breakpoints.get t.regs := by
  obtain ⟨valid, u, hvalid, hcheck⟩ := Exception.bind_ok run
  obtain ⟨yes, stable⟩ := assertSuccess hcheck
  unfold contextValid at hvalid
  simp only [PreSail.readReg_apply, bind, EStateM.bind, pure, EStateM.pure] at hvalid
  by_cases h : 1 ≤ Register.__num_ctx_breakpoints.get s.regs
  · have withState : s = u := by
      have hh : 1 ≤ s.regs.bank_Int .__num_ctx_breakpoints := h
      simp [hh, PreSail.readReg_apply, EStateM.bind, EStateM.pure, EStateM.Result.ok.injEq]
          at hvalid
      exact hvalid.2
    have same := withState.trans stable
    exact ⟨same, same ▸ h⟩
  · have hh : ¬ 1 ≤ s.regs.bank_Int .__num_ctx_breakpoints := h
    simp [hh, yes, EStateM.pure] at hvalid

private theorem rangeState (label : ChoiceLabel) (hi : Int) (s t : State) (value : Int)
    (run : undefined_range_at label 1 hi s = .ok value t) : s = t := by
  unfold undefined_range_at PreSail.undefined_range_at at run
  split at run
  · simp [PreSail.chooseAt, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
      pure, EStateM.pure, EStateM.Result.ok.injEq] at run
    exact run.2
  · simp [throw, throwThe, MonadExceptOf.throw, EStateM.throw] at run

private theorem contextInitFrame (bp : Int) (s t : State)
    (run : (do
      let chosen ← (fun n => Sail.Int.toNatChecked n) <$> undefined_range_at (← occLabel 19) 1 bp
      writeReg Register.__num_ctx_breakpoints (chosen : Int)) s = .ok () t) :
    Register.NUM_BREAKPOINTS.get t.regs = Register.NUM_BREAKPOINTS.get s.regs := by
  obtain ⟨label, u, hlabel, run⟩ := Exception.bind_ok run
  obtain ⟨_, v, hchoice, hwrite⟩ := Exception.bind_ok run
  have saved : u.regs = s.regs := by
    simp only [PreSail.occLabel, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet,
      EStateM.Result.ok.injEq] at hlabel
    rw [← hlabel.2]
  cases hv : undefined_range_at label 1 bp u with
  | error e w => simp [Functor.map, EStateM.map, hv] at hchoice
  | ok value w =>
    have us := rangeState label bp u w value hv
    simp only [Functor.map, EStateM.map, hv, EStateM.Result.ok.injEq] at hchoice
    simp only [PreSail.writeReg_apply, EStateM.Result.ok.injEq] at hwrite
    rw [← hwrite.2, ← hchoice.2, ← us, saved]
    rfl

private theorem debugConfigBounds (s t : State) (run : C27cEnsureDebugConfig () s = .ok () t) :
    2 ≤ Register.NUM_BREAKPOINTS.get t.regs ∧
      1 ≤ Register.__num_ctx_breakpoints.get t.regs := by
  unfold C27cEnsureDebugConfig at run
  obtain ⟨_, _, _, h⟩ := Exception.bind_ok run
  obtain ⟨_, _, _, h⟩ := Exception.bind_ok h
  dsimp only [letFun] at h
  split at h
  focus
    obtain ⟨_, _, _, h⟩ := Exception.bind_ok h
  all_goals
    obtain ⟨_, _, _, h⟩ := Exception.bind_ok h
    obtain ⟨_, _, _, h⟩ := Exception.bind_ok h
    obtain ⟨_, _, _, h⟩ := Exception.bind_ok h
    try dsimp only [letFun] at h
    split at h
    focus
      obtain ⟨_, _, _, h⟩ := Exception.bind_ok h
  all_goals
    obtain ⟨_, _, _, h⟩ := Exception.bind_ok h
    obtain ⟨_, _, _, h⟩ := Exception.bind_ok h
    obtain ⟨bp, bps, hbp, h⟩ := Exception.bind_ok h
    obtain ⟨_, afterCheck, hchk, h⟩ := Exception.bind_ok h
    simp only [PreSail.readReg_apply, EStateM.Result.ok.injEq] at hbp
    obtain ⟨hbounds, same⟩ := assertSuccess hchk
    have positive : 2 ≤ bp := by simp at hbounds; omega
    obtain ⟨_, atCtx, hctx, h⟩ := Exception.bind_ok h
    have bpAtCtx : Register.NUM_BREAKPOINTS.get atCtx.regs = bp := by
      simp only [PreSail.readReg_apply, EStateM.Result.ok.injEq] at hctx
      rw [← hctx.2, ← same, ← hbp.2]
      exact hbp.1
    try dsimp only [letFun] at h
    split at h
    focus
      obtain ⟨_, postInit, hinit, h⟩ := Exception.bind_ok h
      have preserve := contextInitFrame bp atCtx postInit hinit
      have checked := contextChecked bp postInit t (by simpa only [contextValid, pure_bind] using h)
      exact ⟨by rw [← checked.1, preserve, bpAtCtx]; exact positive, checked.2⟩
    have checked := contextChecked bp atCtx t (by simpa only [contextValid, pure_bind] using h)
    exact ⟨by rw [← checked.1, bpAtCtx]; exact positive, checked.2⟩


theorem breakpointCount_lower (s t : State) (count : Int)
    (run : NumBreakpointsImplemented () s = .ok count t) : 2 ≤ count := by
  unfold NumBreakpointsImplemented __IMPDEF_integer ImpDefInt at run
  simp only [beq_self_eq_true, ite_true] at run
  unfold getNumBreakpoints at run
  obtain ⟨_, u, hc, hr⟩ := Exception.bind_ok run
  have bound := (debugConfigBounds s u hc).1
  simp only [PreSail.readReg_apply, EStateM.Result.ok.injEq] at hr
  rw [← hr.1]
  exact bound

private theorem contextCount_lower (bp count : Int) (s t : State)
    (run : NumContextAwareBreakpointsImplemented bp s = .ok count t) : 1 ≤ count := by
  unfold NumContextAwareBreakpointsImplemented at run
  obtain ⟨_, u, hc, hr⟩ := Exception.bind_ok run
  obtain ⟨_, v, hread, hr⟩ := Exception.bind_ok hr
  obtain ⟨_, w, hchk, hr⟩ := Exception.bind_ok hr
  have bound := (debugConfigBounds s u hc).2
  have uEq := (EStateM.Result.ok.inj hread).2
  have vEq := (assertSuccess hchk).2
  simp only [PreSail.readReg_apply, EStateM.Result.ok.injEq] at hr
  rw [← hr.1, ← vEq, ← uEq]
  exact bound

theorem contextCompareRange_ordered (s t : State) (low high : Int)
    (run : ContextMatchingBreakpointRange () s = .ok (low, high) t) : low ≤ high := by
  unfold ContextMatchingBreakpointRange at run
  obtain ⟨bp, u, _, h⟩ := Exception.bind_ok run
  obtain ⟨ctx, v, hctx, h⟩ := Exception.bind_ok h
  have positive := contextCount_lower bp ctx u v hctx
  simp only [pure, EStateM.pure, EStateM.Result.ok.injEq] at h
  by_cases bsmall : bp ≤ 16 <;> by_cases csmall : ctx ≤ 16 <;>
    simp [bsmall, csmall] at h <;> omega


end IsaWitness.Std.Census
