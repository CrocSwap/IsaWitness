/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Code
public import IsaWitness.Release.Export.LineCert.Next
/-! The TLS read is an MRS, so the static check must discharge the register restrictions. -/
@[expose] public section
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release
open IsaWitness.Release.Export.CycleKeepsUserSplitPT IsaWitness.Release.Export.CycleKeepsUserSplitPL
namespace IsaWitness.Release.TwoRun.CalleeSummary.Alloc
open IsaWitness.Release.Export
set_option maxRecDepth 100000

private theorem tls_checked {w : BitVec 32} {f : Form} (hc : classifyForm w = some f)
    (hi : (L6Retry.fullInventory f).isSome = true)
    (ha : (classifyFormAbove f.seeIndex w).all
      (fun g => (L6Retry.fullInventory g).isSome) = true)
    (hn : ls64Forms.all (fun g => !matchesForm g w) = true)
    (hs : WordOK357S w) (he : EsbWord w = false) : LineCert.WordStatic w := by
  simp only [List.all_eq_true, Bool.not_eq_true'] at hn
  refine ⟨⟨f, hc, hi⟩, hs.1.2.1, hs.1.1, he, hs, ?_, ?_, ?_⟩
  · intro f0 g h0 h1
    rw [hc] at h0
    cases h0
    simpa only [h1, Option.all_some] using ha
  · intro g h hm
    have hm' := List.find?_some h
    rw [hn g hm] at hm'
    cases hm'
  · intro see g h hm
    have hm' := List.find?_some h
    rw [hn g hm, Bool.and_false] at hm'
    cases hm'

theorem static_3 : LineCert.WordStatic (word 3) := by
  apply tls_checked (f := IsaWitness.Forms.System.Missing11.Mrs.form)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel⟩,
      fun _ => by unfold regFields357S read357S SysGen.NotImpDefEnc NotPmxevCntrEnc; decide,
      fun h => absurd h (by decide)⟩
  · decide +kernel

end IsaWitness.Release.TwoRun.CalleeSummary.Alloc
