/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.Simd.Access
public import IsaWitness.Release.FormsStep.VectorLogicalReg

public section
namespace IsaWitness.Release.TwoRun.Simd
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SimdAccess IsaWitness.Std.SimdLength IsaWitness.Std.VectorEnable
set_option autoImplicit false

open IsaWitness.Forms.Impl.BtiStep (caseOn caseOff cases)

theorem decode_body {f : Form} {d : FormData f}
    {E : IsaWitness.Forms.Impl.BtiStep.ExecSpec d.Fields}
    (hl : d.lawful = false) (hc : d.cases = cases E f.seeIndex []) (step : d.Step)
    {real : Type} [SailReal real] (x : d.Fields) (pc : Int) {s : State}
    (ready : UserReady f s)
    (hen : featureAt s.regs .FEAT_BTI = true → btiFault (seen f.seeIndex s) = false) :
    (__DecodeA64 (real := real) pc (d.encode x) : SailM Unit) s =
      (E.prog x).run (seen f.seeIndex s) := by
  simp only [FormData.Step, hl, Bool.false_eq_true, ↓reduceIte, hc] at step
  cases hb : featureAt s.regs .FEAT_BTI with
  | false =>
    have hm : caseOff E f.seeIndex [] ∈ cases E f.seeIndex [] := .head _
    rw [step _ hm real x pc s ready (by
      intro a ha
      simp only [caseOff, List.mem_singleton] at ha
      subst a
      simp [Atom.holds, hb])]
    rfl
  | true =>
    have hm : caseOn E f.seeIndex [] ∈ cases E f.seeIndex [] := .tail _ (.head _)
    rw [step _ hm real x pc s ready (by
      intro a ha
      simp only [caseOn, List.mem_singleton] at ha
      subst a
      simp [Atom.holds, hb])]
    let fault := Prog.call (fun s => Call.exc (Exc.branchTargetException (pcBits s)))
      (fun _ => E.prog x)
    change (Prog.test btiFault fault (E.prog x)).run (seen f.seeIndex s) = _
    simp only [Prog.run_test, hen hb, Bool.false_eq_true, ↓reduceIte]

theorem vector_run {n : Nat} (sites : List Nat) (d : Fin 32) (v : Regs → BitVec n)
    (s : State) (h : Access s.regs) :
    (VectorResult.prog sites d v).run s = .ok ()
      (writeEnd d (v s.regs) (BtiStep.bumpsState sites (accessEnd s))) := by
  rw [VectorResult.prog, access_run _ _ h, BtiStep.run_bumps, write_run,
    BtiStep.bumpsState_regs, accessEnd, BtiStep.bumpsState_regs]

end IsaWitness.Release.TwoRun.Simd
