/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Defs.Svc
import IsaWitness.ModelIface.Arch.Exception.Defs.Svc
public import IsaWitness.ModelIface.Arch.Exception.Internal.Stmts
public import IsaWitness.ModelIface.Arch.Exception.Internal.Drive

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! E5' v2: the SVC entry hand-off. Supersedes `SvcSyndrome` (v1), which was false as stated: the
return address
is `NextInstrAddr` = PC + length / 8 (PC + 2 for a T16 encoding), and `UsingAArch32` asserts on a PE
without
AArch64, so `nRW = 0` alone does not make the prefix run. The software-step clause is now the
observable
hypothesis that `SSAdvance` changes no register (true when `MDSCR_EL1.SS = 0` and `DebugTarget`
runs). -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Exception.Drive
namespace IsaWitness.Std.Exception
set_option autoImplicit false
set_option maxHeartbeats 200000

theorem lead_refl (X : SailM Unit) (s : State) (P : SailM Unit → Prop) (h : P X) : Lead X s P :=
  ⟨X, s, h, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩

theorem lead_bindv {α : Type} {x : SailM α} {f : α → SailM Unit} {s : State} {v : α} {P : SailM Unit
    → Prop}
    (hx : Keeps x s v) (hf : ∀ t, Same s t → Lead (f v) t P) : Lead (x >>= f) s P := by
  obtain ⟨t, hr, h1, h2, h3, h4⟩ := hx
  obtain ⟨Y, s', hp, ⟨g1, g2, g3, g4⟩, hY⟩ := hf t ⟨h1, h2, h3, h4⟩
  exact ⟨Y, s', hp, ⟨g1.trans h1, g2.trans h2, g3.trans h3, g4.trans h4⟩,
    by simp only [bind, EStateM.bind, hr]; exact hY⟩

theorem lead_bind {α : Type} {x : SailM α} {f : α → SailM Unit} {s : State} {P : SailM Unit → Prop}
    (hx : ∃ v, Keeps x s v) (hf : ∀ v t, Same s t → Lead (f v) t P) : Lead (x >>= f) s P := by
  obtain ⟨v, hv⟩ := hx
  exact lead_bindv hv (hf v)

theorem pc_plus4 (pc : BitVec 64) :
    Sail.BitVec.castWidth (Sail.BitVec.extractLsb (Sail.BitVec.addInt pc (fdiv_int 32 8))
      (Sail.Int.toNatChecked (((64 : Nat) : Int) - 1)) 0) = (pc + 4 : BitVec 64) := by
  simp only [Sail.BitVec.castWidth, Sail.BitVec.extractLsb, Sail.BitVec.addInt, fdiv_int,
      Sail.Int.toNatChecked]
  rw [dite_eq_left (by decide)]
  apply BitVec.eq_of_toNat_eq
  simp

theorem thisInstrLength_keeps (t : State) (h1 : t.regs.«__ThisInstrEnc» ≠ .__T16) :
    Keeps (ThisInstrLength ()) t 32 := by
  have hr : readReg Register.«__ThisInstrEnc» t = .ok t.regs.«__ThisInstrEnc» t := rfl
  refine ⟨t, ?_, rfl, rfl, rfl, rfl⟩
  simp only [ThisInstrLength, bind, EStateM.bind, hr, pure, EStateM.pure]
  revert h1
  cases t.regs.«__ThisInstrEnc» <;> intro h1 <;> first | rfl | exact absurd rfl h1

theorem nextInstrAddr_keeps (t : State) (h1 : t.regs.«__ThisInstrEnc» ≠ .__T16) :
    Keeps (NextInstrAddr 64) t (t.regs._PC + 4) := by
  unfold NextInstrAddr
  refine keeps_bindv (v := ()) ⟨t, rfl, rfl, rfl, rfl, rfl⟩ fun t1 e1 => ?_
  refine keeps_bindv (v := t1.regs._PC) ⟨t1, rfl, rfl, rfl, rfl, rfl⟩ fun t2 e2 => ?_
  refine keeps_bindv (thisInstrLength_keeps t2 (by rw [e2.1, e1.1]; exact h1)) fun t3 _ => ?_
  have hpc : t1.regs._PC = t.regs._PC := by rw [e1.1]
  refine ⟨t3, ?_, rfl, rfl, rfl, rfl⟩
  rw [← hpc, ← pc_plus4]
  rfl

theorem excSyndrome_keeps (e : Exception) (t : State) :
    ∃ r : ExceptionRecord, Keeps (ExceptionSyndrome e) t r ∧ r.exceptype = e ∧ r.syndrome = 0 :=
  ⟨_, ⟨_, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

theorem syndrome_imm (imm : BitVec 16) :
    BitVec.updateSubrange (0 : BitVec 25) 15 0 imm = imm.zeroExtend 25 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp [BitVec.updateSubrange, BitVec.updateSubrange']

theorem svcSyndromeV2 : SvcSyndromeV2 := by
  intro imm s hU hT hSS hE2
  have same_trans : ∀ {a b c : State}, Same a b → Same b c → Same a c := fun h1 h2 =>
    ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩
  unfold AArch64_CallSupervisor
  refine lead_bindv (v := false) ⟨s, hU, rfl, rfl, rfl, rfl⟩ fun t1 e1 => ?_
  simp only [Bool.false_eq_true, ite_false]
  refine lead_bindv (hSS t1 e1) fun t2 e2 => ?_
  have e12 := same_trans e1 e2
  have ekb : ∀ {α β : Type} {x : SailM α} {f : α → SailM β} {u : State},
      (∃ v, Keeps x u v) → (∀ v t, Same u t → ∃ w, Keeps (f v) t w) → ∃ w, Keeps (x >>= f) u w :=
    fun hx hf => by
      obtain ⟨v, t, hr, h1, h2, h3, h4⟩ := hx
      obtain ⟨w, u, hu, g1, g2, g3, g4⟩ := hf v t ⟨h1, h2, h3, h4⟩
      exact ⟨w, u, by simp only [bind, EStateM.bind, hr]; exact hu, g1.trans h1, g2.trans h2,
          g3.trans h3, g4.trans h4⟩
  refine lead_bind ?_ fun r t3 e3 => ?_
  · refine ekb ⟨_, t2, rfl, rfl, rfl, rfl, rfl⟩ fun v t e => ?_
    simp only [pure_bind, Bool.false_eq_true, ite_false]
    split
    · refine ekb (hE2 t (same_trans e12 e)) fun b t' e' => ?_
      split
      · exact ⟨_, keeps_bindv ⟨t', rfl, rfl, rfl, rfl, rfl⟩ fun t'' _ => keeps_pure _ t''⟩
      · exact ⟨_, keeps_pure _ _⟩
    · exact ⟨_, keeps_pure _ _⟩
  have e13 := same_trans e12 e3
  refine lead_bindv (nextInstrAddr_keeps t3 (by rw [e13.1]; exact hT)) fun t4 e4 => ?_
  obtain ⟨r0, hr0, hty, hsy⟩ := excSyndrome_keeps .Exception_SupervisorCall t4
  refine lead_bindv hr0 fun t5 e5 => ?_
  refine lead_bindv (v := t5.regs.PSTATE) ⟨t5, rfl, rfl, rfl, rfl, rfl⟩ fun t6 e6 => ?_
  have hpc : t3.regs._PC = s.regs._PC := by rw [e13.1]
  have hs : (Sail.BitVec.updateSubrange r0.syndrome 15 0 imm) = imm.zeroExtend 25 := by
    rw [hsy]; exact syndrome_imm imm
  rw [hpc]
  split
  · refine lead_bindv (v := t6.regs.PSTATE) ⟨t6, rfl, rfl, rfl, rfl, rfl⟩ fun t7 _ => ?_
    exact lead_refl _ _ _ ⟨_, _, (by exact hty), (by exact hs), rfl⟩
  · split
    · exact lead_refl _ _ _ ⟨_, _, (by exact hty), (by exact hs), rfl⟩
    · exact lead_refl _ _ _ ⟨_, _, (by exact hty), (by exact hs), rfl⟩

end IsaWitness.Std.Exception
