/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Ec.Defs
import IsaWitness.ModelIface.Arch.Exception.Ec.Defs
public import IsaWitness.ModelIface.Arch.Exception.Internal.Stmts
public import IsaWitness.ModelIface.Arch.Exception.Internal.Drive

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! E5 v2: the exception class for a lower-level source. Supersedes `ExceptionClassLower` (v1),
which was false
as stated: the function draws (sites 671 and 672), so it is a `QueryD` and not a `Query`, and it
asserts IL = 1 for an
AArch64 source, which fails for a T16 encoding. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Exception.Drive
namespace IsaWitness.Std.Exception
set_option autoImplicit false
set_option maxHeartbeats 200000

theorem exceptionClassLowerV2 : ExceptionClassLowerV2 := by
  intro e ec el s hec hlt hU hT
  have same_trans : ∀ {a b c : State}, Same a b → Same b c → Same a c := fun h1 h2 =>
    ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩
  show Keeps _ s _
  unfold AArch64_ExceptionClass
  refine keeps_bindv (v := false) ⟨s, hU, rfl, rfl, rfl, rfl⟩ fun t1 e1 => ?_
  refine keeps_bind (keeps_occ_draw 671 _ (fun l t => ⟨_, rfl⟩) t1) fun _ t2 e2 => ?_
  have e12 := same_trans e1 e2
  have hEL : t2.regs.PSTATE.EL ≠ el := by
    rw [e12.1]; intro h; rw [h] at hlt; exact Nat.lt_irrefl _ hlt
  have hT2 : t2.regs.«__ThisInstrEnc» ≠ .__T16 := by rw [e12.1]; exact hT
  have hTL : ∀ t : State, Same s t → Keeps (ThisInstrLength ()) t 32 := by
    intro t e
    have h1 : t.regs.«__ThisInstrEnc» ≠ .__T16 := e.1 ▸ hT
    have hr : readReg Register.«__ThisInstrEnc» t = .ok t.regs.«__ThisInstrEnc» t := rfl
    refine ⟨t, ?_, rfl, rfl, rfl, rfl⟩
    simp only [ThisInstrLength, bind, EStateM.bind, hr, pure, EStateM.pure]
    revert h1
    cases t.regs.«__ThisInstrEnc» <;> intro h1 <;> first | rfl | exact absurd rfl h1
  have hA : ∀ m, (assert true m : SailM Unit) = pure () := fun _ => rfl
  cases e <;> simp only [ecLower, reduceCtorEq, Option.some.injEq] at hec <;> subst hec
  all_goals simp only [hA, pure_bind, beq_iff_eq, Bool.false_eq_true, ite_false, Bool.not_false,
              Bool.and_true]
  all_goals
    refine keeps_bindv (v := false) ?_ fun t3 e3 => ?_
    · split
      · exact keeps_bindv (v := t2.regs.PSTATE) ⟨t2, rfl, rfl, rfl, rfl, rfl⟩ fun t _ => by
          rw [show (el == t2.regs.PSTATE.EL) = false from by simp [Ne.symm hEL]]; exact keeps_pure _
              t
      · exact keeps_pure _ _
    refine keeps_bind (keeps_occ_draw 672 _ (fun l t => ⟨_, rfl⟩) t3) fun _ t4 e4 => ?_
    try
      refine keeps_bindv (v := 1#1) ?_ fun t5 e5 => ?_
      · split
        · exact keeps_bindv (hTL t4 (same_trans (same_trans e12 e3) e4)) fun t _ => keeps_pure _ t
        · exact keeps_pure _ _
    refine keeps_bindv (v := ()) ⟨_, rfl, rfl, rfl, rfl, rfl⟩ fun t6 _ => ?_
    exact ⟨t6, rfl, rfl, rfl, rfl, rfl⟩

end IsaWitness.Std.Exception
