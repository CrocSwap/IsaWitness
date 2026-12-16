/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.LinearizeCarrier
public import IsaWitness.Std.MemModel.Interface.RunMTBar
public section
/-!
# Bridge: barrier kinds of a Sail run (Lane CO, O-RunBarriers)

`runBars R i` is the list of barrier kinds that cycle step `i`'s Sail log carries, in log order.
Atomic steps carry none (`barsOnCycles_runBars`), and `toIfaceB` is the resulting
`HwRunTraceMTB`.

The mapping `barKindOf` is conservative. A `DMB`/`DSB` with Nonshareable domain, and
`SSBB`/`PSSBB`/`SB`/`barrierExt` (speculation barriers, CSDB), give NO event. Dropping an event
removes `bob` edges, so the conformance premise `ConformsRunMTBar` only gets weaker. Reads-only
types map to `dmbLd`/`dsbLd`, writes-only to `dmbSt`/`dsbSt`, and all to `dmbFull`/`dsbFull`.
The other shareability domains (Inner, Outer, Full system) all count. On a single inner-shareable
domain (one chip) Inner already covers every thread, as herd's `aarch64.cat` assumes.
-/

namespace IsaWitness.Std.MemModel.Bridge
set_option autoImplicit false
open Sail Sail.ConcurrencyInterfaceV1

/-- `DxB` types to the cat barrier kind for `DMB` (`isDmb`) or `DSB`; Nonshareable gives none. -/
@[expose] def dxbKind (isDmb : Bool) (d : ArmFull.DxB) : Option BarrierKind :=
  match d.domain with
  | .MBReqDomain_Nonshareable => none
  | _ =>
    match d.types, isDmb with
    | .MBReqTypes_Reads, true => some .dmbLd
    | .MBReqTypes_Writes, true => some .dmbSt
    | .MBReqTypes_All, true => some .dmbFull
    | .MBReqTypes_Reads, false => some .dsbLd
    | .MBReqTypes_Writes, false => some .dsbSt
    | .MBReqTypes_All, false => some .dsbFull

/-- The cat barrier kind of a Sail barrier (see the module doc). -/
@[expose] def barKindOf : ArmFull.Barrier → Option BarrierKind
  | .Barrier_DMB d => dxbKind true d
  | .Barrier_DSB d => dxbKind false d
  | .Barrier_ISB _ => some .isb
  | _ => none

/-- Barrier kinds of a Sail log, in order. -/
@[expose] def barsOfLog (log : List Sail.ConcurrencyInterfaceV1.Event) : List BarrierKind :=
  log.filterMap fun
    | .barrier b => barKindOf b
    | _ => none

/-- Barrier kinds of step `i` of a run: its cycle log's barriers; none for atomic steps. -/
@[expose] def runBars (R : RunTrace) (i : Nat) : List BarrierKind :=
  match R.steps[i]? with
  | some (.cycle x) => barsOfLog x.log
  | _ => []

theorem barsOnCycles_runBars (R : RunTrace) : Conformance.BarsOnCycles R.toIface (runBars R) := by
  intro i who ws h
  have hi : i.val < R.steps.length := by simpa [RunTrace.toIface] using i.isLt
  have h' : RunStep.toIface R.steps[i.val] = .atomic who ws := by
    have : R.toIface.steps[i.val] = RunStep.toIface R.steps[i.val] := by
      simp [RunTrace.toIface]
    rw [← this]; exact h
  simp only [runBars, List.getElem?_eq_getElem hi]
  revert h'
  cases R.steps[i.val] <;> simp [RunStep.toIface]

/-- The barrier-carrying interface run of a Sail run with a thread map. -/
@[expose] def toIfaceB (R : RunTrace) (thr : Nat → Nat) : Conformance.HwRunTraceMTB :=
  ⟨R.toIface, thr, runBars R⟩

/-- The pinned vDSO seqlock reader barrier: `DMB ISHLD` is `dmbLd`. -/
theorem barKindOf_dmb_ishld :
    barKindOf (.Barrier_DMB ⟨.MBReqDomain_InnerShareable, .MBReqTypes_Reads, false⟩) =
      some .dmbLd := rfl

end IsaWitness.Std.MemModel.Bridge
