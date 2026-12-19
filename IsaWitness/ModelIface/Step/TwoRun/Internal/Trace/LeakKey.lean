/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak
import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.LocFrame.Shared

public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

/-!
# Canonical register key for C6 (proved)

`userContentOf r d` replaces `r`'s user content by `d`'s. With a fixed `d` (e.g. `default`) it is a
  canonical key
of the public registers: two register files have equal keys iff they are `UserContentRegsEq`.
-/

namespace IsaWitness.Std.Leak

open Sail Sail.ConcurrencyInterfaceV1 ArmFull

set_option autoImplicit false

theorem withUserBits_self (a : BitVec 64) : withUserBits a a = a := by
  unfold withUserBits
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not]
  cases a.getLsbD i <;> cases userPstateMask.getLsbD i <;> simp_all

theorem withUserBits_withUserBits (a b c : BitVec 64) : withUserBits (withUserBits a b) c =
  withUserBits a c := by
  unfold withUserBits
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> cases userPstateMask.getLsbD i
    <;> simp_all

theorem userContentOf_self (r : Regs) : userContentOf r r = r := by
  unfold userContentOf
  simp only [Register.TPIDR_EL0, Register.TPIDR2_EL0, Register.SPSR_EL1, Register.SPSR_EL2,
    Regs.ref_BitVec_64_get,
    Regs.ref_BitVec_64_set, withUserBits_self, IsaWitness.Std.rset_self]

/-- Overwriting user content twice keeps only the last. -/
theorem userContentOf_overwrite (a d b : Regs) : userContentOf (userContentOf a d) b =
  userContentOf a b := by
  unfold userContentOf
  simp only [Register.TPIDR_EL0, Register.TPIDR2_EL0, Register.SPSR_EL1, Register.SPSR_EL2,
    Regs.ref_BitVec_64_get,
    Regs.ref_BitVec_64_set]
  congr 1
  funext k
  simp only [RegMap.set]
  repeat' split
  all_goals simp_all [withUserBits_withUserBits]

/-- **Canonical key bridge.** Equal keys give `UserContentRegsEq`. -/
theorem userContentRegsEq_of_key {r1 r2 d : Regs} (h : userContentOf r1 d = userContentOf r2 d) :
    UserContentRegsEq r1 r2 := by
  unfold UserContentRegsEq
  calc r2 = userContentOf r2 r2 := (userContentOf_self r2).symm
    _ = userContentOf (userContentOf r2 d) r2 := (userContentOf_overwrite r2 d r2).symm
    _ = userContentOf (userContentOf r1 d) r2 := by rw [h]
    _ = userContentOf r1 r2 := userContentOf_overwrite r1 d r2

/-- **Converse.** `UserContentRegsEq` gives equal keys for every `d`. -/
theorem key_of_userContentRegsEq {r1 r2 : Regs} (h : UserContentRegsEq r1 r2) (d : Regs) :
    userContentOf r1 d = userContentOf r2 d := by
  unfold UserContentRegsEq at h
  calc userContentOf r1 d = userContentOf (userContentOf r1 r2) d := (userContentOf_overwrite r1 r2
    d).symm
    _ = userContentOf r2 d := by rw [← h]

theorem userContentRegsEq_iff_key (r1 r2 d : Regs) :
    UserContentRegsEq r1 r2 ↔ userContentOf r1 d = userContentOf r2 d :=
  ⟨fun h => key_of_userContentRegsEq h d, userContentRegsEq_of_key⟩

theorem userContentRegsEq_refl (r : Regs) : UserContentRegsEq r r :=
  (userContentOf_self r).symm

/-- Low equivalence is reflexive for every secret set, so the L1 hypotheses are satisfiable. -/
theorem lowEq_refl (D : Nat → Prop) (s : State) : LowEq D s s :=
  ⟨userContentRegsEq_refl s.regs, fun _ _ => rfl, rfl⟩


end IsaWitness.Std.Leak
