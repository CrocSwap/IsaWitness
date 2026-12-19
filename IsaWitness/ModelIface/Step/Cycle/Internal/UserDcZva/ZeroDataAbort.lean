/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.UserDcZva.ZeroPhysV3

/-! # D369/D1046: `ZeroDataAbort` — faulting `AArch64_DataMemZero` path (M7 L3B) -/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Leak
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [IsaWitness.ModelIface.Step.StepFacts]

private theorem bind_okS_da {α β : Type} {x : SailM α} {k : α → SailM β}
    {s s' : State} {a : α} (hx : x s = .ok a s') : (x >>= k) s = k a s' := by
  change EStateM.bind x k s = k a s'
  unfold EStateM.bind; rw [hx]

private theorem stopBind_da {α β : Type} {x : SailM α} {k : α → SailM β} {s t : State}
    {e : Sail.Error exception} (h : x s = .error e t) : (x >>= k) s = .error e t := by
  show EStateM.bind x k s = _
  simp only [EStateM.bind, h]

/-- On a faulting translation of `AArch64_DataMemZero`, execution aborts directly with the
debug/data address and preserves the quiet-walk V3 trace invariants. -/
theorem zero_data_abort_of_walk {s u t : State} {va regval : BitVec 64}
    {acc : AccessDescriptor} {size : Int} {ad : AddressDescriptor}
    (hmte : featureAt s.regs .FEAT_MTE2 = false)
    (tr : AArch64_TranslateAddress va acc true size (bumpState 1677 s) = .ok ad u)
    (fault : IsFault ad = true)
    (abort : AArch64_Abort (if ad.fault.statuscode == Fault.Fault_Debug then va else regval)
      ad.fault u = .error (.User (.Error_ExceptionTaken ())) t) :
    AArch64_DataMemZero regval va acc size s = .error (.User (.Error_ExceptionTaken ())) t := by
  let x := bumpState 1677 s
  have mte : HaveMTE2Ext () x = .ok false x := by
    rw [HaveMTE2Ext, feature_run, show x.regs = s.regs from rfl, hmte]
  have debug : IsDebugException ad.fault u = .ok (ad.fault.statuscode == Fault.Fault_Debug) u := by
    have ne : (ad.fault.statuscode != Fault.Fault_None) = true := fault
    unfold IsDebugException
    simp only [ArmFull.assert, PreSail.assert, ne, ↓reduceIte, pure_bind]
    rfl
  unfold AArch64_DataMemZero
  refine (bind_okS_da (s' := x) rfl).trans ?_
  refine (bind_okS_da (a := false) (s' := x) ?_).trans ?_
  · rw [bind_okS_da mte]; rfl
  simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
  refine (bind_okS_da (a := false) (s' := x) ?_).trans ?_
  · rw [bind_okS_da mte]; rfl
  simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
  rw [bind_okS_da tr, ite_eq_left fault]
  refine stopBind_da ?_
  rw [bind_okS_da debug]
  cases h : (ad.fault.statuscode == Fault.Fault_Debug) <;>
    simpa only [h, Bool.false_eq_true, ↓reduceIte] using abort

end IsaWitness.Std.Leak
