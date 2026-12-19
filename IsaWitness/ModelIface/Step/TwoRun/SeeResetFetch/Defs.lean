/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Model

@[expose] public noncomputable section
namespace IsaWitness.ModelIface.Step.TwoRun.SeeIndep
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false

/-- Two states agree on everything except possibly `Register.SEE`. -/
def SeeEq (s1 s2 : State) : Prop :=
  s2 = { s1 with regs := Register.SEE.set (Register.SEE.get s2.regs) s1.regs }

/-- `m` is invariant under arbitrary changes to `Register.SEE`. -/
structure SeeIndep {α : Type} (m : SailM α) : Prop where
  run : ∀ s1 s2 a t1, SeeEq s1 s2 → m s1 = .ok a t1 →
    ∃ t2, m s2 = .ok a t2 ∧ SeeEq t1 t2

def SeeIndepE {ε α : Type} (m : SailME ε α) : Prop :=
  SeeIndep (ExceptT.run m)

end IsaWitness.ModelIface.Step.TwoRun.SeeIndep
