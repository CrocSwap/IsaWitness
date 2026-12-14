/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.A64EL0
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.A64EL0
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.Outcome
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section

/-! # `KeepsA64EL0` through v10's restoring try (R6, D476 / D487)

Model v10 (patch 012) wraps the AutoGen MSR handler in `AArch64_AutoGen_SysRegWriteRestoringXt`: a
    `sailTryCatch`
whose handler writes `X[t]` back when `restore_xt` and rethrows. `X_set` changes only a
    general-purpose register
(`xset_frame`), so the rethrown error keeps `PSTATE` and `Branchtypetaken`, and `KeepsA64EL0` passes
    through
(`ka_restoringXt`), for either value of `restore_xt`. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false

/-- `write_gpr` changes only a general-purpose register. -/
theorem write_gpr_frame (k : Nat) (v : BitVec 64) (s : State) :
    ∃ t, write_gpr k v s = .ok () t ∧ t.regs.PSTATE = s.regs.PSTATE ∧
      t.regs.Branchtypetaken = s.regs.Branchtypetaken := by
  unfold write_gpr
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
  | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 => exact ⟨_, rfl, rfl, rfl⟩
  | _ + 30 => exact ⟨_, rfl, rfl, rfl⟩

/-- `X_set` changes only a general-purpose register; a failed assertion leaves the state unchanged
    and is not a user exception. -/
theorem xset_frame (n : Int) (w : Nat) (v : BitVec w) (s : State) :
    match X_set n w v s with
    | .ok _ t => t.regs.PSTATE = s.regs.PSTATE ∧ t.regs.Branchtypetaken = s.regs.Branchtypetaken
    | .error e t => t = s ∧ ∃ msg, e = .Assertion msg := by
  unfold X_set set_R
  by_cases h1 : ((n ≥b 0) && (n ≤b 31)) = true <;> by_cases h2 : ((w == 32) || (w == 64)) = true <;>
    by_cases h3 : (n != 31) = true <;>
    simp only [ArmFull.assert, PreSail.assert, h1, h2, h3, ite_true, ite_false,
               Bool.false_eq_true, bind,
      EStateM.bind, pure, EStateM.pure, throw, throwThe, MonadExcept.throw, MonadExceptOf.throw,
          EStateM.throw]
  all_goals first
    | exact ⟨trivial, trivial⟩
    | exact ⟨rfl, rfl⟩
    | exact ⟨rfl, _, rfl⟩
    | exact ⟨trivial, _, rfl⟩
    | (obtain ⟨t, ht, hp,
               hb⟩ := write_gpr_frame (Int.toNatChecked n) (Sail.BitVec.zeroExtend v 64) s
       rw [ht]; exact ⟨hp, hb⟩)

/-- The restoring wrapper keeps `KeepsA64EL0` whenever the wrapped AutoGen handler does. -/
theorem ka_restoringXt {el op0 : BitVec 2} {op1 : BitVec 3} {CRn : BitVec 4} {op2 : BitVec 3}
    {CRm : BitVec 4}
    {t : Int} (b : Bool) (v : BitVec 64)
    (hm : KeepsA64EL0 (AArch64_AutoGen_SysRegWrite el op0 op1 CRn op2 CRm t)) :
    KeepsA64EL0 (AArch64_AutoGen_SysRegWriteRestoringXt el op0 op1 CRn op2 CRm t b v) := by
  intro s h0 hn
  have h := hm s h0 hn
  unfold AArch64_AutoGen_SysRegWriteRestoringXt
  simp only [sailTryCatch, PreSail.sailTryCatch, EStateM.tryCatch, EStateM.Backtrackable.restore,
    EStateM.dummyRestore]
  cases hr : AArch64_AutoGen_SysRegWrite el op0 op1 CRn op2 CRm t s with
  | ok a t' => rw [hr] at h; exact h
  | error e t' =>
    rw [hr] at h
    cases e with
    | User u =>
      cases b with
      | false =>
        simpa only [ite_false, Bool.false_eq_true, bind, EStateM.bind, pure, EStateM.pure,
                    ArmFull.sailThrow,
          PreSail.sailThrow, EStateM.throw] using h
      | true =>
        have hx := xset_frame t 64 v t'
        simp only [ite_true, bind, EStateM.bind]
        cases hxs : X_set t 64 v t' with
        | ok _ t'' =>
          rw [hxs] at hx
          simp only [ArmFull.sailThrow, PreSail.sailThrow, EStateM.throw, A64EL0OK]
          simp only [A64EL0OK] at h
          refine ⟨?_, ?_⟩
          · rw [hx.1]; exact h.1
          · unfold BttNotReset; rw [hx.2]; exact h.2
        | error e2 t'' =>
          rw [hxs] at hx; obtain ⟨rfl, msg, rfl⟩ := hx
          simp only [A64EL0OK] at h ⊢; exact h.2
    | _ => simpa only [EStateM.throw, A64EL0OK] using h

/-- A lifted call that always ends in an error at a non-reset state, at EL0 when the error is a user
    exception,
cuts the rest of a `SailME` block
    (generalises `ka_bindME_undef`, whose error state is the input state). -/
theorem ka_bindME_err {ε β : Type} {x : SailM Unit} {k : Unit → SailME ε β}
    (hx : ∀ s, AtEL0 s → ∃ e t, x s = .error e t ∧ BttNotReset t.regs ∧
      ∀ ue, e = .User ue → t.regs.PSTATE.EL = 0#2) :
    KeepsA64EL0ME ((liftM x : SailME ε Unit) >>= k) := by
  intro s h0 _
  obtain ⟨e, t, hxs, hb, he⟩ := hx s h0
  change A64EL0MERes (EStateM.bind (EStateM.bind x (fun a => pure (Except.ok a)))
                      (ExceptT.bindCont k) s)
  cases e with
  | User ue => simp only [EStateM.bind, hxs, A64EL0MERes]; exact ⟨Or.inl (he ue rfl), hb⟩
  | _ => simp only [EStateM.bind, hxs, A64EL0MERes]; exact hb

/-- If the AutoGen handler throws `Undefined` at the input state, the restoring wrapper ends in an
    error at a
non-reset state, at EL0 for a user exception (the input state, or it with `X[t]` restored). -/
theorem restoringXt_undef {el op0 : BitVec 2} {op1 : BitVec 3} {CRn : BitVec 4} {op2 : BitVec 3}
    {CRm : BitVec 4}
    {t : Int} (b : Bool) (v : BitVec 64)
    (hm : ∀ s, s.regs.PSTATE.EL = 0#2 →
      AArch64_AutoGen_SysRegWrite el op0 op1 CRn op2 CRm t s = .error (.User (.Error_Undefined ()))
          s) :
    ∀ s, AtEL0 s → ∃ e u, AArch64_AutoGen_SysRegWriteRestoringXt el op0 op1 CRn op2 CRm t b v s =
        .error e u ∧
      BttNotReset u.regs ∧ ∀ ue, e = .User ue → u.regs.PSTATE.EL = 0#2 := by
  intro s h0
  unfold AArch64_AutoGen_SysRegWriteRestoringXt
  simp only [sailTryCatch, PreSail.sailTryCatch, EStateM.tryCatch, EStateM.Backtrackable.restore,
    EStateM.dummyRestore, hm s h0.1]
  cases b with
  | false =>
    refine ⟨.User (.Error_Undefined ()), s, ?_, h0.2, fun _ _ => h0.1⟩
    simp only [ite_false, Bool.false_eq_true, bind, EStateM.bind, pure, EStateM.pure,
      ArmFull.sailThrow, PreSail.sailThrow, EStateM.throw]
  | true =>
    have hx := xset_frame t 64 v s
    simp only [ite_true, bind, EStateM.bind]
    cases hxs : X_set t 64 v s with
    | ok _ u =>
      rw [hxs] at hx
      refine ⟨.User (.Error_Undefined ()), u, ?_, ?_, fun _ _ => ?_⟩
      · simp only [ArmFull.sailThrow, PreSail.sailThrow, EStateM.throw]
      · unfold BttNotReset; rw [hx.2]; exact h0.2
      · rw [hx.1]; exact h0.1
    | error e2 u =>
      rw [hxs] at hx; obtain ⟨rfl, msg, rfl⟩ := hx
      exact ⟨_, _, rfl, h0.2, fun _ h => by cases h⟩

end IsaWitness.Std.UserView.Decode
