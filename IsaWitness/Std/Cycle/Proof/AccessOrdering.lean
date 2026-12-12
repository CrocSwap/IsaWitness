/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.EntryCycle387
public import IsaWitness.Std.Cycle.Proof.FpEffectsPrefix
public import IsaWitness.Std.Cycle.Proof.FormGapCtx
public import IsaWitness.Std.Cycle.Proof.AccessErrorCalls
public import IsaWitness.Std.Cycle.Proof.DirectErrorCall
import all IsaWitness.Std.Model.SimdAccess.Defs
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Base.Schema.Defs

/-! # AccessOrdering: SIMD/FP access guards keep the relaxed FP form exit

`AccessExit W x q`: under every call guard `G` for which `q`'s calls satisfy `ErrorCallQ`, every
start `t` with `G t.regs` and `ExecInvP W x t` gives `FormExitFP q x t`. It is control-closed, holds for the
access trap, the undefined raise and the streaming trap, and so lifts through `checkFpen` / `checkAdvSimd`. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.SimdControlFacts
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

@[expose] def AccessExit (W : Footprint) (x : State) (q : Prog) : Prop :=
  ∀ G, q.CallArgs @ErrorCallQ G → ∀ t, G t.regs → ExecInvP W x t → FormExitFP q x t

namespace AccessExit
variable {W : Footprint} {x : State}

theorem of_all {q : Prog} (h : ∀ t, ExecInvP W x t → FormExitFP q x t) : AccessExit W x q :=
  fun _ _ t _ hi => h t hi

theorem of_fpStop {q : Prog} (h : FpStop q) : AccessExit W x q :=
  of_all fun _ hi => FpStop.exit h (execInv_iff.1 (execInvW_iff.1 hi.1).1).1

private theorem execInvP_bump {t : State} (site : Nat) (hi : ExecInvP W x t) : ExecInvP W x (bumpState site t) :=
  ⟨execInvW_same (s := t) (t := bumpState site t) rfl rfl rfl hi.1, hi.2⟩

theorem closed : ControlClosed (AccessExit W x) where
  test {c a b} ha hb := by
    intro G hG t hg hi
    obtain ⟨ga, gb⟩ := hG
    cases hc : c t
    · have e : (Prog.test c a b).run t = b.run t := by simp [hc]
      have := hb _ gb t ⟨hg, t, rfl, hc⟩ hi
      intro u; rw [e]; exact this u
    · have e : (Prog.test c a b).run t = a.run t := by simp [hc]
      have := ha _ ga t ⟨hg, t, rfl, hc⟩ hi
      intro u; rw [e]; exact this u
  bump {site k} hk := by
    intro G hG t hg hi u
    obtain ⟨h1, h2⟩ := hk G hG (bumpState site t) hg (execInvP_bump site hi) u
    exact ⟨fun e he hk' hw => h1 e he hk' hw, fun he => h2 he⟩

theorem choice {α : Type} {site : Nat} {d : Undef α} {k : α → Prog} (hd : d.Safe)
    (h : ∀ v, AccessExit W x (k v)) : AccessExit W x (.choose site d k) := by
  intro G hG t hg hi u
  obtain ⟨v, hv⟩ := undef_pure d hd (nextLabel site t) (bumpState site t)
  obtain ⟨h1, h2⟩ := h v G (hG v) (bumpState site t) hg (execInvP_bump site hi) u
  refine ⟨fun e he hk' hw => ?_, fun he => ?_⟩
  · rw [Prog.run_choose, hv] at he; exact h1 e he hk' hw
  · rw [Prog.run_choose, hv] at he; exact h2 he

theorem call_done {α : Type} {c : State → Call α}
    (h : ∀ t, ErrorCallQ t (c t) → ExecInvP W x t →
      RunOK2 (fun _ => True) (fun v => projRegs v = projRegs x) (TakenRegs x) ((c t).run t)) :
    AccessExit W x (.call c fun _ => .done) := by
  intro G hG t hg hi u
  have hr := h t (hG.1 t hg) hi
  have pt := projRegs_of_execInvP hi
  rw [Prog.run_call]
  generalize (c t).run t = res at hr ⊢
  cases res with
  | ok v t' =>
    refine ⟨fun e he => ?_, fun he => ?_⟩ <;> simp [Prog.run, pure, EStateM.pure] at he
  | error err t' =>
    cases err with
    | User e =>
      simp only [RunOK2] at hr
      refine ⟨fun e' he hk _ => ?_, fun he => ?_⟩
      · cases he
        have no : IsExceptionTaken e = false := by
          cases e <;> simp [IsUNDEFINED, IsUNPREDICTABLE, IsExceptionTaken] at hk ⊢
        simp only [no, Bool.false_eq_true, ite_false] at hr
        exact hr.2.trans pt.symm
      · cases he
        simp only [IsExceptionTaken, ite_true] at hr
        exact (takenRegsFP_congr pt.symm).1 (takenRegsFP_of_takenRegs hr.2)
    | _ => exact hr.elim

theorem fpTrap (el : BitVec 2) : AccessExit W x (SimdAccess.fpTrap el) := by
  unfold SimdAccess.fpTrap
  exact call_done fun _ hq hi => fpAccess_projection hi hq

theorem undefined : AccessExit W x (.raise fun _ => .Error_Undefined ()) := by
  intro G _ t _ _ u
  refine ⟨fun e he _ _ => ?_, fun he => ?_⟩
  · rw [Prog.run_raise] at he; cases he; rfl
  · rw [Prog.run_raise] at he; cases he

private theorem safe_rec : (Undef.model ModelGen.ExceptionRecord).Safe := by
  intro _ _; exact ⟨_, rfl⟩
private theorem safe_pa : (Undef.model ModelGen.PASpace).Safe := by
  intro _ _; exact ⟨_, rfl⟩

theorem streaming : AccessExit W x SimdAccess.streamingTrap :=
  SimdControlFacts.streamingTrap closed (fun _ => choice safe_rec fun _ => choice safe_pa fun _ =>
    choice trivial fun _ => call_done fun _ hq hi => directErrorCall hi hq ⟨rfl, rfl⟩)

theorem checkFpen {p : Prog} (h : AccessExit W x p) : AccessExit W x (SimdAccess.checkFpen p) :=
  SimdControlFacts.checkFpen closed h fpTrap undefined

theorem checkAdvSimd {p : Prog} (h : AccessExit W x p) : AccessExit W x (SimdAccess.checkAdvSimd p) :=
  checkFpen (SimdControlFacts.checkStreaming closed h streaming)

end AccessExit

/-- **AccessOrdering.** The SIMD/FP access guards keep the relaxed form exit of the body. -/
theorem formExitFP_checkAdvSimd {W : Footprint} {x r : State} {p : Prog} (hi : ExecInvP W x r)
    (hp : ∀ t, ExecInvP W x t → FormExitFP p x t)
    (args : (SimdAccess.checkAdvSimd p).CallArgs @ErrorCallQ (fun _ => True)) :
    FormExitFP (SimdAccess.checkAdvSimd p) x r :=
  AccessExit.checkAdvSimd (AccessExit.of_all hp) _ args r trivial hi

theorem formExitFP_checkFpen {W : Footprint} {x r : State} {p : Prog} (hi : ExecInvP W x r)
    (hp : ∀ t, ExecInvP W x t → FormExitFP p x t)
    (args : (SimdAccess.checkFpen p).CallArgs @ErrorCallQ (fun _ => True)) :
    FormExitFP (SimdAccess.checkFpen p) x r :=
  AccessExit.checkFpen (AccessExit.of_all hp) _ args r trivial hi

theorem formExitFP_checkAdvSimd_fpStop {W : Footprint} {x r : State} {p : Prog} (hi : ExecInvP W x r)
    (hp : FpStop p) (args : (SimdAccess.checkAdvSimd p).CallArgs @ErrorCallQ (fun _ => True)) :
    FormExitFP (SimdAccess.checkAdvSimd p) x r :=
  AccessExit.checkAdvSimd (AccessExit.of_fpStop hp) _ args r trivial hi

end
end IsaWitness.Std.Cycle.Proof
