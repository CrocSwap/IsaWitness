/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Eret.Defs
import IsaWitness.ModelIface.Arch.Exception.Eret.Defs
public import IsaWitness.ModelIface.Arch.Exception.Internal.Walk
public import IsaWitness.ModelIface.Arch.Exception.Internal.Irq

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! E4' v2: the `ERET` body hand-off (no pointer authentication). Supersedes `EretBody` (v1), which
was false
as stated: `ELR_read__1` asserts `EL != EL0`, and `SPSR_read` asserts `N == 32` on an AArch32 PE;
both readers
also draw (sites 1343, 1152). `return_exception` records an event, so it stays in the continuation.
-/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Exception.Drive
namespace IsaWitness.Std.Exception
set_option autoImplicit false
set_option maxHeartbeats 200000

theorem bv1_cases (x : BitVec 1) : x = 0#1 ∨ x = 1#1 := by
  have := x.isLt
  obtain h | h : x.toNat = 0 ∨ x.toNat = 1 := by omega
  · exact Or.inl (BitVec.eq_of_toNat_eq (by simp [h]))
  · exact Or.inr (BitVec.eq_of_toNat_eq (by simp [h]))

theorem rq_read_sp0 (r : State) : RQ r (readReg Register.SP_EL0) r.regs.SP_EL0 :=
  fun t e => ⟨t, by rw [← e.1]; rfl, rfl, rfl, rfl, rfl⟩
theorem rq_read_sp1 (r : State) : RQ r (readReg Register.SP_EL1) r.regs.SP_EL1 :=
  fun t e => ⟨t, by rw [← e.1]; rfl, rfl, rfl, rfl, rfl⟩
theorem rq_read_sp2 (r : State) : RQ r (readReg Register.SP_EL2) r.regs.SP_EL2 :=
  fun t e => ⟨t, by rw [← e.1]; rfl, rfl, rfl, rfl, rfl⟩
theorem rq_read_sp3 (r : State) : RQ r (readReg Register.SP_EL3) r.regs.SP_EL3 :=
  fun t e => ⟨t, by rw [← e.1]; rfl, rfl, rfl, rfl, rfl⟩

theorem rq_read_elr1 (r : State) : RQ r (readReg Register.ELR_EL1) (Register.ELR_EL1.get r.regs) :=
  fun t e => ⟨t, by rw [← e.1]; rfl, rfl, rfl, rfl, rfl⟩
theorem rq_read_elr2 (r : State) : RQ r (readReg Register.ELR_EL2) (Register.ELR_EL2.get r.regs) :=
  fun t e => ⟨t, by rw [← e.1]; rfl, rfl, rfl, rfl, rfl⟩
theorem rq_read_elr3 (r : State) : RQ r (readReg Register.ELR_EL3) (Register.ELR_EL3.get r.regs) :=
  fun t e => ⟨t, by rw [← e.1]; rfl, rfl, rfl, rfl, rfl⟩

theorem occ_keeps (n : Nat) (t : State) : ∃ l, Keeps (PreSail.occLabel n) t l :=
  ⟨_, _, rfl, rfl, rfl, rfl, rfl⟩
theorem undef_bv_keeps (l : ChoiceLabel) (n : Nat) (t : State) : ∃ v, Keeps (undefined_bitvector_at
    l n) t v :=
  ⟨_, _, rfl, rfl, rfl, rfl, rfl⟩

set_option hygiene false in
local macro "wsimp" : tactic =>
    `(tactic| (try simp (config := { decide := true }) only [ite_true, ite_false,
  Bool.false_eq_true, pure_bind, bind_assoc, Bool.true_and, Bool.false_and, Bool.and_true,
      Bool.and_false,
  Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or, hEL, hSP, EL0, EL1, EL2, EL3, elrAt,
      spAt, bne,
  Bool.not_true, Bool.not_false]))

set_option hygiene false in
local macro "kstep" : tactic => `(tactic| first
  | with_reducible exact keeps_pure _ _
  | exact rq_read_elr1 s _ (by assumption)
  | exact rq_read_elr2 s _ (by assumption)
  | exact rq_read_elr3 s _ (by assumption)
  | exact rq_read_sp0 s _ (by assumption)
  | exact rq_read_sp1 s _ (by assumption)
  | exact rq_read_sp2 s _ (by assumption)
  | exact rq_read_sp3 s _ (by assumption)
  | with_reducible refine kr (by assumption) (rq_read_pstate s) fun _ _ => ?_
  | with_reducible refine kr (by assumption) (rq_read_elr1 s) fun _ _ => ?_
  | with_reducible refine kr (by assumption) (rq_read_elr2 s) fun _ _ => ?_
  | with_reducible refine kr (by assumption) (rq_read_elr3 s) fun _ _ => ?_
  | with_reducible refine kr (by assumption) (rq_pure s ()) fun _ _ => ?_
  | with_reducible refine kr_ex (by assumption) (occ_keeps _ _) fun _ _ _ => ?_
  | with_reducible refine kr_ex (by assumption) (undef_bv_keeps _ _ _) fun _ _ _ => ?_)

theorem elr_read_rq (s : State) (h0 : s.regs.PSTATE.EL ≠ 0#2) : RQ s (ELR_read__1 ()) (elrAt s.regs)
    := by
  intro u eu
  unfold ELR_read__1 ELR_read
  have hSP : True := trivial
  rcases bv2_cases s.regs.PSTATE.EL with hEL | hEL | hEL | hEL
  · exact absurd hEL h0
  all_goals
    repeat (wsimp; kstep)


theorem sp_read_rq (s : State) : RQ s (SP_read ()) (spAt s.regs) := by
  intro u eu
  unfold SP_read
  rcases bv1_cases s.regs.PSTATE.SP with hSP | hSP <;>
    rcases bv2_cases s.regs.PSTATE.EL with hEL | hEL | hEL | hEL <;>
    repeat (wsimp; kstep)

theorem eretBodyV2 : EretBodyV2 := by
  intro s h0 hT hU
  unfold execute_aarch64_instrs_branch_unconditional_eret
  refine lr (same_refl' s) hT fun t1 e1 => ?_
  refine lr e1 (elr_read_rq s h0) fun t2 e2 => ?_
  refine lr e2 (sp_read_rq s) fun t3 e3 => ?_
  simp only [Bool.false_eq_true, ite_false, pure_bind]
  exact lead_refl _ _ _ rfl

end IsaWitness.Std.Exception
