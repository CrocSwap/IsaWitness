/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.T0_3
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import ArmFull.SpecializationV1
public import IsaWitness.ModelIface.Step.Cycle.CycleNoMEDefs
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleNoME

/-!
# `ModelIface.Step.Export.TryCatchOk`: a caught block with a normal run (D2122 T6 (2e))

* `sailTryCatch_of_ok`: when the body of a `sailTryCatch` runs normally, the whole runs normally,
  to the same value and state (the handler is not entered).

Model-level step for `Release.TwoRun.BodyOk` (rwcheck C9: the model's `sailTryCatch` is unfolded
here, in the model-interface namespace). This states no timing guarantee.
-/

public section
namespace IsaWitness.ModelIface.Step.TryCatchOk
open Sail Sail.ConcurrencyInterfaceV1 ArmFull IsaWitness.Std
set_option autoImplicit false

/-- A `sailTryCatch` whose body runs normally runs normally. -/
theorem sailTryCatch_of_ok {α : Type} {x : SailM α} {h : exception → SailM α} {s u : State}
    {v : α} (hx : x s = .ok v u) : (sailTryCatch x h : SailM α) s = .ok v u := by
  simp only [ArmFull.sailTryCatch, PreSail.sailTryCatch, EStateM.tryCatch, hx]

/-- `sailTryCatch_of_ok`'s hypothesis holds (D2049 witness). -/
theorem sailTryCatch_of_ok_witness :
    ∃ (α : Type) (x : SailM α) (_h : exception → SailM α) (s u : State) (v : α),
      x s = .ok v u :=
  ⟨Unit, pure (), fun _ => pure (), default, default, (), rfl⟩

end IsaWitness.ModelIface.Step.TryCatchOk
