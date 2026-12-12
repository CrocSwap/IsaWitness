module
public import IsaWitness.Std.Cycle.Proof.TypedBytesGates
public import IsaWitness.Std.Cycle.Proof.TypedBytesAccess
public import IsaWitness.Std.Arch.Memory.Internal.MemReadPair
public import IsaWitness.Std.Arch.Memory.Internal.MemSet2D
public import IsaWitness.Std.Arch.Memory.Internal.StoreCross
import all IsaWitness.Std.Arch.Memory.Internal.MemReadPair
import all IsaWitness.Std.Arch.Memory.Defs.StoreStmt
public import IsaWitness.Std.Cycle.Proof.TypedBytesBind
public import IsaWitness.Std.Cycle.Proof.S3TypedSingleBytes
public import IsaWitness.Std.Cycle.Proof.S3TypedSingle
public import IsaWitness.Std.UserView.Leak.Internal.Leak.TypedMemQuantities
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1Mem
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleMemCallDischargeRel2
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleMemCallDischarge

import all IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1MemRel2
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
namespace IsaWitness.Std.Leak.TypedMem
set_option autoImplicit false
public section
variable {W : Footprint} {sX : State} {acc : AccessDescriptor} {va : BitVec 64} {n : Nat}

theorem vb_false {α : Type} {P : VByte → Prop} {x : SailM Bool} {k : Bool → SailM α}
    (hx : ∀ s, ExecInvW W sX s → Runs x s (fun b t => b = false ∧ Frame s t))
    (hk : Bytes W sX P (k false)) : Bytes W sX P (x >>= k) :=
  vb_before (Q := fun b => b = false) hx (fun _ h => h.symm ▸ hk)

theorem order_gate (s : State) (_inv : ExecInvW W sX s) :
    Runs (do pure ((← HaveLRCPC3Ext ()) && false)) s (fun b t => b = false ∧ Frame s t) := by
  refine Runs.bind ⟨_, _, feature_run .FEAT_LRCPC3 s, ?_⟩
  exact Runs.pure ⟨Bool.and_false _, Frame.refl _⟩

theorem order_pair_gate (pair : Bool) (s : State) (_inv : ExecInvW W sX s) :
    Runs (do pure ((← (do pure ((← HaveLRCPC3Ext ()) && pair))) && false)) s
      (fun b t => b = false ∧ Frame s t) := by
  refine Runs.bind (Runs.bind ⟨_, _, feature_run .FEAT_LRCPC3 s, ?_⟩)
  refine Runs.pure (Runs.pure ?_)
  exact ⟨Bool.and_false _, Frame.refl _⟩

theorem aligned_mod (width : SizeOK n) (h : IsAligned__1 va n = true) :
    va.toNat % n = 0 := by
  cases hx : isAligned va n
  · rw [isAligned1_false va n width hx] at h; cases h
  · exact beq_iff_eq.mp hx

theorem full_quantity {p : Bool} (width : SizeOK n)
    (al : IsAligned__1 va (if p then (Int.toNatChecked ((n : Int).ediv 2) : Int) else (n : Int)) = true)
    (np : ¬(p && IsAligned__1 va (if p then (Int.toNatChecked ((n : Int).ediv 2) : Int) else (n : Int))) = true) :
    inQuantity16 va n := by
  rw [al, Bool.and_true] at np
  rw [ite_eq_right np] at al
  exact inQuantity16_of_aligned width (beq_iff_eq.mpr (aligned_mod width al))

theorem pair_quantities {p : Bool} (hp : p = true → n = 8 ∨ n = 16)
    (h : (p && IsAligned__1 va (if p then (Int.toNatChecked ((n : Int).ediv 2) : Int) else (n : Int))) = true) :
    let k := Int.toNatChecked ((n : Int).ediv 2)
    SizeOK k ∧ inQuantity16 va k ∧ inQuantity16 (BitVec.addInt va k) k := by
  obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
  rw [ite_eq_left h1] at h2
  have hw : SizeOK (Int.toNatChecked ((n : Int).ediv 2)) := by
    unfold SizeOK
    rcases hp h1 with rfl | rfl <;> decide
  exact ⟨hw,quantities_of_halves hw (aligned_mod hw h2)⟩

theorem ordered_alignment {p : Bool} (width : SizeOK n) (hp : p = true → n = 8 ∨ n = 16)
    (h : isAligned va n = true) :
    IsAligned__1 va (if p then (Int.toNatChecked ((n : Int).ediv 2) : Int) else (n : Int)) = true := by
  apply readAlignment width hp
  cases p
  · exact h
  · unfold isAligned at h ⊢
    simp only [beq_iff_eq, ↓reduceIte] at h ⊢
    rcases hp rfl with rfl | rfl <;> omega

end
end IsaWitness.Std.Leak.TypedMem
