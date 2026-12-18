/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Return
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Result
public import IsaWitness.Release.Export.CalleeSummary.Push.Summary
/-! Summary for the nonempty active list case of lean_alloc_small_object_core. -/
@[expose] public noncomputable section
open IsaWitness.Std
namespace IsaWitness.Release.TwoRun.CalleeSummary.Alloc
open IsaWitness.Release.Export.CalleeSummary
set_option autoImplicit false

/-- The warm summary at load base `b` (D2440). -/
def summary (α : Type) (b : BitVec 64) : Summary where
  entry := IsaWitness.Release.Export.KitPie.atB b entry
  words := words
  Site := Site
  Region := fun pc => ∃ k < warmLen,
    pc = IsaWitness.Release.Export.KitPie.atB b entry + BitVec.ofNat 64 (4 * k)
  Pre := fun s => IsaWitness.Release.Export.CalleeSummary.Alloc.PreAt α
    IsaWitness.Release.Export.CalleeSummary.Alloc.Warm s ∧ s.regs.PSTATE.EL = 0#2 ∧
    IsaWitness.Release.Export.CalleeSummary.Push.EntryFetch s ∧
    (chosen b s).Ok ∧ (chosen b s).RetOk ∧ Inv (chosen b s) s 0 s
  fuel := fun _ => warmLen
  Post := AllocatedX α
  Footprint := fun s => (chosen b s).foot

end IsaWitness.Release.TwoRun.CalleeSummary.Alloc
