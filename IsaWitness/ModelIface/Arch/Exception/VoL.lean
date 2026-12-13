/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.Vo
public import IsaWitness.ModelIface.Arch.Exception.Internal.Drive

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! The vector-offset block at target EL1 from EL0: offset `0x400` (lower EL, AArch64). -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Exception.Drive
namespace IsaWitness.Std.Exception
set_option autoImplicit false
set_option maxHeartbeats 200000

theorem voBlock_el1_from_el0 (off : Int) (s : State) (hEL : s.regs.PSTATE.EL = 0#2)
    (hIH : ∀ t, Same s t → ∃ b, Keeps (IsInHost ()) t b)
    (hE0 : ∀ t, Same s t → Keeps (ELUsingAArch32 0#2) t false) :
    Keeps (voBlock 1#2 off) s (off + 1024) := by
  have same_trans : ∀ {a b c : State}, Same a b → Same b c → Same a c := fun h1 h2 =>
    ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩
  unfold voBlock
  refine keeps_bindv (v := s.regs.PSTATE) ⟨s, rfl, rfl, rfl, rfl, rfl⟩ fun t1 e1 => ?_
  simp only [hEL]
  rw [if_pos (by decide)]
  refine keeps_bind (keeps_occ_draw 719 _ (fun l t => ⟨_, rfl⟩) t1) fun _ t2 e2 => ?_
  rw [if_neg (by decide)]
  have e12 := same_trans e1 e2
  obtain ⟨b, hb⟩ := hIH t2 e12
  have hEL2 : (1#2 == EL2) = false := by decide
  have hsub : BitVec.subInt (1#2) 1 = 0#2 := by decide
  refine keeps_bindv (v := false) ?_ fun t4 e4 => ?_
  · refine keeps_bindv (v := false) ?_ fun t3 e3 => ?_
    · refine keeps_bindv hb fun t3 e3 => ?_
      cases b
      · simp only [Bool.false_eq_true, if_false, hEL2, Bool.and_false]
        exact keeps_bindv (keeps_pure false t3) fun t _ => keeps_pure _ t
      · simp only [if_true]
        refine keeps_bind ⟨_, keeps_bindv (v := t3.regs.PSTATE) ⟨t3, rfl, rfl, rfl, rfl, rfl⟩
          fun t _ => keeps_pure _ t⟩ fun v t _ => ?_
        rw [hEL2, Bool.and_false]
        exact keeps_pure _ _
    · simp only [Bool.false_eq_true, if_false, hsub]
      exact hE0 t3 (same_trans e12 e3)
  · simp only [Bool.false_eq_true, if_false]
    exact keeps_pure _ _

end IsaWitness.Std.Exception
