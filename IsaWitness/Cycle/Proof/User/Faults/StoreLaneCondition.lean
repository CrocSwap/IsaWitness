/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.Kit

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
namespace IsaWitness.Cycle.Proof.User.Faults
set_option autoImplicit false

/-- Error-preservation certificate for SIMD structure store programs: every error preserves
`projRegs` identically (zero vector register mutations). -/
def StoreLaneRun (p : Prog) : Prop :=
  ∀ s e t, p.run s = .error e t → projRegs t = projRegs s

end IsaWitness.Cycle.Proof.User.Faults
