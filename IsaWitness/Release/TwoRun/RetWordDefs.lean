/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.RetOffDefs
public import IsaWitness.ModelIface.Step.Interface.Ready

/-!
# `Release.TwoRun.RetWordDefs`: the `RET` word's closure record (D2122 E-ret, definitions)

* `retFp`: the registers a normal return of `RET Xn`'s decode can change: `SEE`, `BTypeNext`,
  `Branchtypetaken`, `_PC`, `__BranchTaken` and the cycle's ambient bookkeeping `CycleAmbient`.
* `RetFrame s t`: `t` has `s`'s memory, is `StepReady`, and differs from `s` only on `retFp`.
* `RetStepInv I`: what `RET`'s decode step needs of the start label's `I` part: `I` kept along
  `RetFrame`, and the per-state readiness facts (`StepReady`, `ProfOffInv`, implementation
  parameters, census).
Definitions only. Not a CT0 claim.
-/

@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Std.UserView (StepReady)
namespace IsaWitness.Release.TwoRun.RetWord
set_option autoImplicit false

/-- The registers a normal return of `RET`'s decode can change. -/
def retFp : Footprint :=
  [Loc.bInt .SEE, .field .BTypeNext, .field .Branchtypetaken, .field ._PC, .field .__BranchTaken] ++
    CycleAmbient

/-- `t` is a normal-return state of `RET`'s decode from `s`, as far as `I` may see it. -/
def RetFrame (s t : State) : Prop :=
  t.mem = s.mem ∧ StepReady t ∧ Footprint.restore retFp s.regs t.regs = s.regs

/-- The closure record of the `RET` word (single-run, relative; no pairs). -/
structure RetStepInv (I : State → Prop) : Prop where
  keep : ∀ s t, I s → RetFrame s t → I t
  ready : ∀ s, I s → StepReady s
  prof : ∀ s, I s → ProfOffInv s.regs
  impl : ∀ s, I s → ImplementationParametersWellFormed s.regs
  census : ∀ s, I s → CensusReady s.regs

end IsaWitness.Release.TwoRun.RetWord
