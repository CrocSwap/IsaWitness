/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Kit.UserView
public import IsaWitness.ModelIface.Arch.Exception.Eret

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-!
# Shadow equivalences: saved return address

`UserView.elrAt` restates the model's `ELR_read__1` (the saved return address at the current
Exception level). It is
the same function as `Exception.elrAt`, whose model equivalence is `Exception.elr_read_rq`;
`elrAt_eq` ties the two,
so the user view inherits that proved equivalence.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Shadow
set_option autoImplicit false

theorem elrAt_eq (r : Regs) : UserView.elrAt r = Exception.elrAt r := by
  unfold UserView.elrAt Exception.elrAt
  by_cases h1 : r.PSTATE.EL = 1#2 <;> by_cases h2 : r.PSTATE.EL = 2#2 <;> simp_all <;> rfl

/-- The user view's saved return address is what the model's `ELR_read__1` returns at EL1-3. -/
theorem elr_read_userView (s : State) (h0 : s.regs.PSTATE.EL ≠ 0#2) :
    Exception.RQ s (ELR_read__1 ()) (UserView.elrAt s.regs) := by
  rw [elrAt_eq]; exact Exception.elr_read_rq s h0

end IsaWitness.Std.Shadow

