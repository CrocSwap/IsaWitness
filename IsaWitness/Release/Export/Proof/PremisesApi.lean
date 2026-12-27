/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.Assumptions.PremisesFacts
public import IsaWitness.Cycle.Interface.StateFacts

@[expose] public noncomputable section

/-! # User Lane L1: `L1CycleStartPremises` ↔ `S3HypFullG` (D1040, v10 `Release.Premises.Api`) -/

open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Release

open IsaWitness.Release.Export.Assumptions
namespace IsaWitness.Release.Export.Proof
set_option autoImplicit false

theorem svcHost_of_hcr {s t : State} (host : SvcHost s)
    (eq : Register.HCR_EL2.get t.regs = Register.HCR_EL2.get s.regs) : SvcHost t := by
  unfold SvcHost; rw [eq]; exact host

end IsaWitness.Release.Export.Proof
