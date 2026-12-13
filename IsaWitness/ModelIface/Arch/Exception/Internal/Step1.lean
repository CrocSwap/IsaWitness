/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.Seg
public import IsaWitness.ModelIface.Arch.Exception.Internal.Obs
public import IsaWitness.ModelIface.Arch.Exception.Feat

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! Forward step over the first segment of `takeTail` (AArch64 source state): an observed
architectural
exception passes through `MaybeZeroSVEUppers` into `seg2`. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Exception
set_option autoImplicit false
set_option maxHeartbeats 200000

theorem takeTail_step (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int)
    (s t : State) (e : exception)
    (h : takeTail el rec ret off false s = .error (.User e) t)
    (hU : UsingAArch32 () s = .ok false s)
    (hMZ : ∀ e' u, MaybeZeroSVEUppers el s ≠ .error (.User e') u) :
    ∃ u, MaybeZeroSVEUppers el s = .ok () u ∧ seg2 el rec ret off false false u = .error (.User e) t
        := by
  rw [takeTail_unfold] at h
  simp only [bind, EStateM.bind, hU, pure, EStateM.pure, Bool.false_eq_true, if_false] at h
  rcases hm : MaybeZeroSVEUppers el s with ⟨v, u⟩ | ⟨e', u⟩ <;> rw [hm] at h
  · exact ⟨u, rfl, h⟩
  · cases h
    exact absurd hm (hMZ _ _)

end IsaWitness.Std.Exception
