/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.DefsP.T1
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import ArmFull.Fn.M1094
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.TypedMemDefs
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.TraceBind
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.TypedMemDefs

@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions IsaWitness.Std
namespace IsaWitness.Std.Leak.TypedMem
set_option autoImplicit false
set_option maxHeartbeats 1500000

private theorem after_guard {α : Type} {c : Prop} [Decidable c]
    {m : SailM Unit} {f : Unit → SailM α} {s t : State} {v : α}
    (h : (if c then m >>= f else f ()) s = .ok v t) :
    ∃ z, f () z = .ok v t := by
  split at h
  · obtain ⟨_,z,_,run⟩ := bind_ok_elim h
    exact ⟨z,run⟩
  · exact ⟨s,h⟩

/-- The width assertion immediately before PhysMemRead rules out a partial final byte. -/
theorem atomic_width {k : Nat} {va : BitVec 64} {cmp op old : BitVec k}
    {acc : AccessDescriptor} {s t : State} (run : MemAtomic va cmp op acc s = .ok old t) :
    ∃ n, k = 8*n ∧ SizeOK n := by
  unfold MemAtomic at run
  obtain ⟨_,_,_,run⟩ := bind_ok_elim run
  obtain ⟨_,_,supported,run⟩ := bind_ok_elim run
  have hs := (assert_ok_elim _ _ supported).1
  iterate 5 obtain ⟨_,_,_,run⟩ := bind_ok_elim run
  obtain ⟨_,run⟩ := after_guard run
  obtain ⟨_,_,_,run⟩ := bind_ok_elim run
  obtain ⟨_,run⟩ := after_guard run
  obtain ⟨_,_,_,run⟩ := bind_ok_elim run
  obtain ⟨_,run⟩ := after_guard run
  obtain ⟨_,_,_,run⟩ := bind_ok_elim run
  obtain ⟨_,_,exactWidth,_⟩ := bind_ok_elim run
  have hw := beq_iff_eq.mp (assert_ok_elim _ _ exactWidth).1
  refine ⟨Sail.Int.toNatChecked ((Sail.BitVec.length op : Int).ediv 8),?_,?_⟩
  · simp only [Sail.BitVec.length] at hw ⊢
    omega
  · simpa only [SizeOK, Bool.or_eq_true, beq_iff_eq] using hs

end IsaWitness.Std.Leak.TypedMem
