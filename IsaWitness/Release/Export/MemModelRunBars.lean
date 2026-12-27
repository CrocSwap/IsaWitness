/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.MemModelRunBarData
public import IsaWitness.Release.Export.MemModelLinearizeCarrierFacts
public import IsaWitness.Std.MemModel.Interface.RunMTBar
open IsaWitness.Std.MemModel.Bridge (RunTrace)
public section
/-!
# Bridge: barrier kinds of a Sail run (Lane CO, O-RunBarriers)

`runBars R i` is the list of barrier kinds that cycle step `i`'s Sail log carries, in log order.
Atomic steps carry none (`barsOnCycles_runBars`). This is the only admissible choice of `bars`
(burn-5 r4 B1).

The mapping `barKindOf` is conservative. A `DMB`/`DSB` with Nonshareable domain, and
`SSBB`/`PSSBB`/`SB`/`barrierExt` (speculation barriers, CSDB), give NO event. Dropping an event
removes `bob` edges, so the premise `ConformsRunMTBarSail` only gets weaker. Reads-only
types map to `dmbLd`/`dsbLd`, writes-only to `dmbSt`/`dsbSt`, and all to `dmbFull`/`dsbFull`.
The other shareability domains (Inner, Outer, Full system) all count. On a single inner-shareable
domain (one chip) Inner already covers every thread, as herd's `aarch64.cat` assumes.
-/

namespace IsaWitness.Std.MemModel.Bridge
open IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Bridge
set_option autoImplicit false
open Sail Sail.ConcurrencyInterfaceV1

theorem barsOnCycles_runBars (R : RunTrace) : IsaWitness.Std.MemModel.Conformance.BarsOnCycles R.toIface (runBars R) := by
  intro i who ws h
  have hi : i.val < R.steps.length := by simpa [IsaWitness.Std.MemModel.Bridge.RunTrace.toIface] using i.isLt
  have h' : IsaWitness.Std.MemModel.Bridge.RunStep.toIface R.steps[i.val] = .atomic who ws := by
    have : R.toIface.steps[i.val] = IsaWitness.Std.MemModel.Bridge.RunStep.toIface R.steps[i.val] := by
      simp [IsaWitness.Std.MemModel.Bridge.RunTrace.toIface]
    rw [← this]; exact h
  simp only [runBars, List.getElem?_eq_getElem hi]
  revert h'
  cases R.steps[i.val] <;> simp [IsaWitness.Std.MemModel.Bridge.RunStep.toIface]

end IsaWitness.Std.MemModel.Bridge
