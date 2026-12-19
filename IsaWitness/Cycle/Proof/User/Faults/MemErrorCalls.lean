/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Faults.MemoryCallKinds
public import IsaWitness.Cycle.Proof.User.Faults.ErrorCallsDefs

@[expose] public noncomputable section

/-! # User Lane L5B (`M3`): `MemErrorCalls` — `ErrorCalls` algebra for memory call kinds (D1124) -/

open Sail ArmFull
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof

namespace IsaWitness.Cycle.Proof.User.Faults
set_option autoImplicit false

theorem memErrorCalls {Q : ∀ {α : Type}, State → Call α → Prop} {E : State → Prop}
    {W : Footprint} {r : State} {term : ∀ {α : Type}, Call α → Prop}
    (hRead : ErrorCalls @Q E W readCallKinds r @term)
    (hWrite : ErrorCalls @Q E W writeCallKinds r @term)
    (hAtom : ErrorCalls @Q E W atomicCallKinds r @term) :
    ErrorCalls @Q E W memCallKinds r @term :=
  fun a u hm hi hq => ErrorCalls.append (ErrorCalls.append hRead hWrite) hAtom a u hm hi hq

theorem storeCall_in_writeCallKinds : CallKind.write ∈ writeCallKinds := by
  simp [writeCallKinds]

theorem readCall_in_readCallKinds : CallKind.read ∈ readCallKinds := by
  simp [readCallKinds]

end IsaWitness.Cycle.Proof.User.Faults
