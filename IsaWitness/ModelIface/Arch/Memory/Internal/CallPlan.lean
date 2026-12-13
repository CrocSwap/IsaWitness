/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Memory.Defs.CallPlan
import IsaWitness.ModelIface.Arch.Memory.Defs.CallPlan
public import IsaWitness.ModelIface.Arch.Memory.Internal.MemReadCrossPlan
public import IsaWitness.ModelIface.Arch.Memory.Internal.MemSet2D

public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

namespace IsaWitness.Std.Mem.Store
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
    IsaWitness.Std.Translate

private theorem memReadPair_model (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) (pair : Bool)
    (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) :
    Mem_read__1 va n acc pair = Mem_read__2 va n acc pair false := by
  have allowed : (n == 1 || n == 2 || n == 4 || n == 8 || n == 16) = true := by
    rcases hn with rfl | rfl | rfl | rfl | rfl <;> rfl
  unfold Mem_read__1
  simp only [allowed, ArmFull.assert, PreSail.assert, ↓reduceIte, pure_bind]
  funext s
  simp only [Functor.map, EStateM.map]
  cases Mem_read__2 va n acc pair false s <;> simp only [Sail.BitVec.castWidth_eq]

theorem readCallPlan_holds : ReadCallPlan := by
  intro s va acc n pair c plan I A M size pairSize scope planEq planOk present little ordered
  obtain ⟨v, t, hrun, post⟩ := memRead2_plan s va acc n pair false c plan I A M size
    (fun hp => ⟨pairSize hp, rfl⟩) scope planEq planOk present little ordered
  refine ⟨v, t, ?_, ?_, post⟩
  · change Mem_read__1 va n acc pair s = .ok v t
    rw [memReadPair_model va n acc pair size]
    exact hrun
  · intro hpair
    subst pair
    change Mem_read va n acc s = .ok v t
    rw [memRead_eq va n acc size, memReadPair_model va n acc false size]
    exact hrun


theorem writeCallPlan_holds : WriteCallPlan := by
  intro s va acc n pair hi v c plan I A M size pairSize scope planEq planOk little ordered
  obtain ⟨t, hrun, post⟩ := memSet2_plan_holds s va acc n pair hi v c plan I A M size
    pairSize scope planEq planOk little ordered
  refine ⟨t, hrun, ?_, ?_, post⟩
  · intro hhi
    subst hi
    change Mem_set__1 va n acc pair v s = .ok () t
    simpa only [Mem_set__1, Sail.BitVec.castWidth_eq] using hrun
  · intro hpair hhi
    subst pair
    subst hi
    change Mem_set va n acc v s = .ok () t
    simpa only [Mem_set, Sail.BitVec.castWidth_eq] using hrun


end IsaWitness.Std.Mem.Store
