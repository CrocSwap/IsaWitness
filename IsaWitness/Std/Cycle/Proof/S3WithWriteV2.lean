/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.S3WriteV2
public import IsaWitness.Std.Base.Schema.Defs
open Sail ArmFull IsaWitness.Std
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
@[expose] public section

/-- Override exactly the ordinary write clause. Parameterizing the input predicate
keeps the definition independent of the dispatcher and its proof modules. -/
def WithWriteV2 (Q : ∀ {α : Type}, State → Call α → Prop)
    (security : Regs → SecurityState) (tx : Regs → Bool) :
    ∀ {α : Type}, State → Call α → Prop
  | _, u, .mem (.write _ n a _) => WriteArgsV2 u.regs.PSTATE.EL (security u.regs) (tx u.regs) n a
  | _, u, c => Q u c

end
end IsaWitness.Std.Cycle.Proof
