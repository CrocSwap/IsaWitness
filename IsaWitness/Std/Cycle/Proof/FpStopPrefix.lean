/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.FpStickySets
public import IsaWitness.Std.Cycle.Proof.FpTrapExit
public import IsaWitness.Std.Cycle.Proof.TakenRegsFP
public import IsaWitness.Std.Forms.ScalarFP.Effects
public import IsaWitness.Std.Kit.SimdControlFacts
import IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Model.SimdAccess.Defs
import all IsaWitness.Std.Cycle.Proof.S3Exact.Defs

open Sail ArmFull IsaWitness.Std.UserView IsaWitness.Std.Forms.ScalarFP
open IsaWitness.Std.SimdControlFacts
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

-- CORE: compose cumulative writes up to the first taken FP exception.
@[expose] def FpStop (p : Prog) : Prop :=
  ∀ {x s : State}, ExecW x s → ∀ {e t}, p.run s = .error (.User e) t →
    e = .Error_ExceptionTaken () ∧ CycleEpilogueReady t ∧ fpTrapExit t ∧
      ProjRegsFP (projRegs s) (projRegs t)

namespace FpStop

theorem control : ControlClosed FpStop := by
  constructor
  · intro check yes no hy hn x s h e t hr
    rw [Prog.run_test] at hr
    split at hr
    · exact hy h hr
    · exact hn h hr
  · intro site p hp x s h e t hr
    rw [Prog.run_bump] at hr
    exact hp (s := bumpState site s) (execW_same (s := s) rfl rfl rfl h) hr

theorem write {p : Prog} {f : Regs → Regs}
    (fr : Footprint.Frames [.field .FPSR] f)
    (pr : ∀ s : State, ProjRegsFP (projRegs s) (projRegs {s with regs := f s.regs}))
    (hp : FpStop p) :
    FpStop (.setRegs (fun _ => f) [.field .FPSR] (fun _ => fr) p) := by
  intro x s h e t hr
  rw [Prog.run_setRegs] at hr
  have hw := execW_set (fun _ => f) [.field .FPSR]
    (by simp only [List.mem_singleton]; rintro _ rfl; decide) (fun _ => fr) s h
  obtain ⟨he, ht, hc, hp'⟩ := hp hw hr
  exact ⟨he, ht, hc, projRegsFP_trans (pr s) hp'⟩

theorem trap (except : FPExc) : FpStop (takeFP except) := by
  intro x s h e t hr
  obtain ⟨u, hu, ready, ec, eq, _⟩ := takeFP_exit h except
  rw [hu] at hr
  cases hr
  exact ⟨rfl, ready, ec, eq.symm ▸ projRegsFP_refl _⟩

theorem process (except : FPExc) (fpcr : BitVec 64) {p : Prog} (hp : FpStop p) :
    FpStop (processException except fpcr p) := by
  have flag : FpStop (setFlag except p) :=
    write (setCumulative_frames except) (fun s => projRegsFP_setCumulative s except) hp
  unfold processException
  apply control.bump
  unfold exceptionGate SimdAccess.testRegs
  split
  · refine control.test (askFullA64 control ?_) (trap except)
    intro b
    cases b
    · exact flag
    · exact trap except
  · exact flag

end FpStop
end
end IsaWitness.Std.Cycle.Proof

