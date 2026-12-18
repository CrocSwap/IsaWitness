/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Run
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Reading
public import IsaWitness.Release.Export.CalleeSummary.Push.Summary
/-!
# `Release.TwoRun.CalleeSummary.DecRef.Summary`: the Local fast path's contract (D2309 C3)

`lean_dec_ref_cold` + `mi_free` on RC1 with a local page that keeps another block, at load
base `b` (Doug D2440): the Spec's `PreAt … Local` at `b + mapSlot`, at EL0, the entry fetch,
and the trace data `chosen b s` well formed; 46 cycles; `ReleasedX`; footprint the seven stores.
-/
@[expose] public noncomputable section
open IsaWitness.Std
namespace IsaWitness.Release.TwoRun.CalleeSummary.DecRef
open IsaWitness.Release.Export.CalleeSummary
set_option autoImplicit false

def summary (α : Type) (b : BitVec 64) : Summary where
  entry := b + entry
  words := words
  Site := Site
  Region := fun pc => ∃ k < fastLen, pc = b + (entry + BitVec.ofNat 64 (4 * idx k))
  Pre := fun s => IsaWitness.Release.Export.CalleeSummary.DecRef.PreAt α (b + mapSlot)
    (IsaWitness.Release.Export.CalleeSummary.DecRef.Local α) s ∧ s.regs.PSTATE.EL = 0#2 ∧
    IsaWitness.Release.Export.CalleeSummary.Push.EntryFetch s ∧
    (chosen b s).Ok ∧ (chosen b s).RetOk ∧ Inv (chosen b s) s 0 s
  fuel := fun _ => fastLen
  Post := ReleasedX α (b + mapSlot)
  Footprint := fun s => (chosen b s).foot

end IsaWitness.Release.TwoRun.CalleeSummary.DecRef
