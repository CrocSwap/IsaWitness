/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.FreeObj.Run
public import IsaWitness.Release.TwoRun.CalleeSummary.FreeObj.Reading
public import IsaWitness.Release.Export.CalleeSummary.Push.Summary
@[expose] public noncomputable section
open IsaWitness.Std
namespace IsaWitness.Release.TwoRun.CalleeSummary.FreeObj
open IsaWitness.Release.Export.CalleeSummary
set_option autoImplicit false


/-- The local constructor path. The final invariant gives the exact post-store byte view
on untagged addresses. The allocator interpretation is downstream of this machine summary. -/
def summary (b : BitVec 64) : Summary where
  entry := b + foEntry
  words := words
  Site := Site
  Region := fun pc => ∃ k < fastLen, pc = b + pcOf (idx k)
  Pre := fun s => s.regs.PSTATE.EL = 0#2 ∧
    IsaWitness.Release.Export.CalleeSummary.Push.EntryFetch s ∧
    (chosen b s).Ok ∧ (chosen b s).RetOk ∧ Inv (chosen b s) s 0 s
  fuel := fun _ => fastLen
  Post := fun s t => Inv (chosen b s) s fastLen t
  Footprint := fun s => (chosen b s).foot

end IsaWitness.Release.TwoRun.CalleeSummary.FreeObj
