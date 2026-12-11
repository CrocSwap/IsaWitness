/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.MsrWriteWrapperRules
import all IsaWitness.Chip.GB10.MsrWritePhase
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemEl0UndefinedWrite02
import all IsaWitness.Std.UserView.Decode.Forms.Internal.ResetSelectors
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import Lean

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.Kit.Closure
namespace IsaWitness.Chip.GB10.MsrPhase
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

private theorem oslar_raw (el : BitVec 2) (rt : BitVec 5) (s : State) (user : s.regs.PSTATE.EL = 0#2) :
    AArch64_AutoGen_SysRegWrite el 2#2 0#3 1#4 4#3 0#4 rt.toNat s =
      .error (.User (.Error_Undefined ())) s := by
  have leaf := SystemEl0Undefined.OSLAR_EL1_SysRegWrite_749a6107662da2a0_el0 el 2#2 0#3 1#4 4#3 0#4 rt.toNat s user
  have part : AArch64_AutoGen_SysRegWrite__seg0 el 2#2 0#3 1#4 4#3 0#4 rt.toNat s =
      .error (.User (.Error_Undefined ())) s := by
    unfold AArch64_AutoGen_SysRegWrite__seg0
    simp (config := {decide := true}) only [bind, EStateM.bind, pure,
      ite_false, ite_true, leaf]
  unfold AArch64_AutoGen_SysRegWrite
  simp only [bind, EStateM.bind, part]

open Lean Elab Tactic in
elab "msr_oslar_exit " candidate:term : tactic => withMainContext do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).consumeMData
  guard (t.getAppFn.isConstOf ``KeepsME)
  let prog := t.getAppArgs.back!.consumeMData
  guard (prog.getAppFn.isConstOf ``Bind.bind)
  let args := prog.getAppArgs
  let lhs := args[args.size - 2]!.consumeMData
  guard (lhs.getAppFn.isConstOf ``liftM || lhs.getAppFn.isConstOf ``MonadLiftT.monadLift ||
    lhs.getAppFn.isConstOf ``MonadLift.monadLift)
  guard (lhs.getAppArgs.back!.consumeMData.getAppFn.isConstOf ``ArmFull.Functions.AArch64_AutoGen_SysRegWrite)
  evalTactic (← `(tactic| exact msr_bindME_undef $candidate))

private theorem oslar_wrapper (rt : BitVec 5) : Keeps (AArch64_SysRegWrite 2 0 1 0 4 rt.toNat) := by
  unfold AArch64_SysRegWrite
  apply msr_runSME
  repeat' first | msr_oslar_exit (oslar_raw _ rt) | msr_wrapper_step

/-- The full Sail system-register write, including its pre-dispatch and post-dispatch actions.
Every register selector and every Rt follows the readiness phase induced by the actual result. -/
theorem sysRegWrite_phase (op0 op1 crn crm op2 : Int) (rt : BitVec 5) :
    Keeps (AArch64_SysRegWrite op0 op1 crn crm op2 rt.toNat) := by
  by_cases reset : op0 = 3 ∧ crn = 12 ∧ crm = 0 ∧ op2 = 2 ∧ (op1 = 0 ∨ op1 = 4 ∨ op1 = 6)
  · obtain ⟨rfl, rfl, rfl, rfl, selector⟩ := reset
    intro s ctx
    rw [sysRegWrite_resetSelectors_el0 op1 rt s ((cycleExecReady_iff s).1 ctx.phase).1.user selector]
    exact ctx.same (skipState_regs _ _)
  by_cases oslar : op0 = 2 ∧ crn = 1 ∧ crm = 0 ∧ op1 = 0 ∧ op2 = 4
  · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := oslar
    exact oslar_wrapper rt
  have hnotreset : ∀ b : Bool,
      ((((((op0 == 3) && ((crn == (BitVec.toNat 0xC#4)) : Bool)) &&
        (((op1 == 6) || (op1 == 4)) || (op1 == 0))) && (op2 == 2)) && (crm == 0)) && b) = false := by
    intro b
    apply Bool.eq_false_iff.mpr
    intro h
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨o0, cn⟩, choice⟩, o2⟩, cm⟩, -⟩ := h
    apply reset ⟨o0, cn, cm, o2, ?_⟩
    rcases choice with (h6 | h4) | h0
    · exact Or.inr (Or.inr h6)
    · exact Or.inr (Or.inl h4)
    · exact Or.inl h0
  have hnotos : (((((crm == 0) && (crn == 1)) && (op0 == 2)) && (op1 == 0)) && (op2 == 4)) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨cm, cn⟩, o0⟩, o1⟩, o2⟩ := h
    exact oslar ⟨o0, cn, cm, o1, o2⟩
  unfold AArch64_SysRegWrite
  apply msr_runSME
  repeat' msr_source_cut
  -- Reset and OS unlock have each been handled on their precise selector above.
  all_goals (exfalso; first
    | (rename_i hbad; rw [hnotreset] at hbad; exact Bool.false_ne_true hbad)
    | exact Bool.false_ne_true (hnotos.symm.trans (by assumption)))

end IsaWitness.Chip.GB10.MsrPhase
end
