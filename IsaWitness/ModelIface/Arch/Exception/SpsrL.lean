/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.Spsr
public import IsaWitness.ModelIface.Arch.Exception.Internal.Drive

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! The SPSR block at target EL1 from EL0: the saved PSR, with BTYPE possibly zeroed (only with
  FEAT_BTI). -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Exception.Drive
namespace IsaWitness.Std.Exception
set_option autoImplicit false
set_option maxHeartbeats 200000

theorem keeps_bind_ex {α β : Type} {x : SailM α} {f : α → SailM β} {s : State} {P : β → Prop}
    (hx : ∃ v, Keeps x s v) (hf : ∀ v t, Same s t → ∃ w, P w ∧ Keeps (f v) t w) :
    ∃ w, P w ∧ Keeps (x >>= f) s w := by
  obtain ⟨v, t, hr, h1, h2, h3, h4⟩ := hx
  obtain ⟨w, hp, u, hu, g1, g2, g3, g4⟩ := hf v t ⟨h1, h2, h3, h4⟩
  exact ⟨w, hp, u, by simp only [bind, EStateM.bind, hr]; exact hu, g1.trans h1, g2.trans h2,
      g3.trans h3, g4.trans h4⟩

theorem keeps_bindv_ex {α β : Type} {x : SailM α} {f : α → SailM β} {s : State} {v : α} {P : β →
    Prop}
    (hx : Keeps x s v) (hf : ∀ t, Same s t → ∃ w, P w ∧ Keeps (f v) t w) :
    ∃ w, P w ∧ Keeps (x >>= f) s w := by
  obtain ⟨t, hr, h1, h2, h3, h4⟩ := hx
  obtain ⟨w, hp, u, hu, g1, g2, g3, g4⟩ := hf t ⟨h1, h2, h3, h4⟩
  exact ⟨w, hp, u, by simp only [bind, EStateM.bind, hr]; exact hu, g1.trans h1, g2.trans h2,
      g3.trans h3, g4.trans h4⟩

theorem spsrBlock_el1_from_el0 (rec : ExceptionRecord) (s : State) (p : BitVec 64) (bti : Bool)
    (hEL : s.regs.PSTATE.EL = 0#2)
    (hPSR : ∀ t, Same s t → Keeps (GetPSRFromPSTATE .AArch64_NonDebugState 64) t p)
    (hBTI : ∀ t, Same s t → Keeps (HaveBTIExt ()) t bti)
    (hU : ∀ t, Same s t → Keeps (UsingAArch32 ()) t false)
    (hCU : ∀ t, Same s t → ∃ b, Keeps (ConstrainUnpredictableBool .Unpredictable_ZEROBTYPE) t b) :
    ∃ v, (∃ zb : Bool, (zb = true → bti = true) ∧ v = if zb then
        Sail.BitVec.updateSubrange p 11 10 0b00#2 else p) ∧
      Keeps (spsrBlock 1#2 rec) s v := by
  have same_refl : ∀ a : State, Same a a := fun a => ⟨rfl, rfl, rfl, rfl⟩
  have same_trans : ∀ {a b c : State}, Same a b → Same b c → Same a c := fun h1 h2 =>
    ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩
  unfold spsrBlock
  refine keeps_bindv_ex (hPSR s (same_refl s)) fun t1 e1 => ?_
  have hEL1 : t1.regs.PSTATE.EL = 0#2 := by rw [e1.1]; exact hEL
  refine keeps_bindv_ex (v := false) ?_ fun t2 e2 => ?_
  · refine keeps_bindv (v := t1.regs.PSTATE) ⟨t1, rfl, rfl, rfl, rfl, rfl⟩ fun t _ => ?_
    simp only [hEL1, pure_bind, show (0#2 == EL1) = false by decide, Bool.false_and,
        Bool.false_eq_true, if_false]
    exact keeps_pure _ _
  simp only [Bool.false_eq_true, if_false, pure_bind]
  have e12 := same_trans e1 e2
  cases bti
  · refine keeps_bindv_ex (v := false) ?_ fun t3 e3 => ?_
    · exact keeps_bindv (hBTI t2 e12) fun t _ => by
        simp only [Bool.false_eq_true, if_false]; exact keeps_pure _ _
    simp only [Bool.false_eq_true, if_false]
    exact ⟨p, ⟨false, fun h => absurd h (by simp), by simp⟩, keeps_pure _ _⟩
  · refine keeps_bindv_ex (v := true) ?_ fun t3 e3 => ?_
    · exact keeps_bindv (hBTI t2 e12) fun t et => by
        simp only [if_true]; exact keeps_bindv (hU t (same_trans e12 et)) fun t' _ =>
            keeps_pure _ t'
    simp only [if_true]
    have e123 := same_trans e12 e3
    refine keeps_bind_ex (keeps_occ_draw 720 _ (fun l t => ⟨_, rfl⟩) t3) fun _ t4 e4 => ?_
    split
    · exact keeps_bindv_ex (keeps_pure false t4) fun t5 _ =>
        ⟨p, ⟨false, fun _ => trivial, by simp⟩, keeps_pure _ t5⟩
    · obtain ⟨b, hb⟩ := hCU t4 (same_trans e123 e4)
      exact keeps_bindv_ex hb fun t5 _ => ⟨_, ⟨b, fun _ => trivial, rfl⟩, keeps_pure _ t5⟩

end IsaWitness.Std.Exception
