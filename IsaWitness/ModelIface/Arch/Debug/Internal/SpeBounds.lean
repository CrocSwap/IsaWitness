/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.FieldRun

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.Census

set_option autoImplicit false

/-- The width test in `BranchTo` precedes its call to `SPEBranch`. -/
theorem spe_branch_target_width {width : Nat} (target : BitVec width) (s t : State)
    (h : (if (Sail.BitVec.length target == 64) then
      (do let aarch32 ← UsingAArch32 (); pure !aarch32) else pure false) s = .ok true t) :
    width = 64 := by
  by_cases hw : width = 64
  · exact hw
  · simp [Sail.BitVec.length, hw, pure, EStateM.pure] at h

/-- Both SPE target assertions have this same width test. `SPEISB` and
`BranchNotTaken` pass a 64-bit PC, and `BranchTo` checks its target width. -/
theorem spe_target_assert {width : Nat} (target : BitVec width) (hw : width = 64) (msg : String) :
    (ArmFull.assert (55 <b Sail.BitVec.length target) msg : SailM Unit) = pure () := by
  subst width
  rfl


end IsaWitness.Std.Census
