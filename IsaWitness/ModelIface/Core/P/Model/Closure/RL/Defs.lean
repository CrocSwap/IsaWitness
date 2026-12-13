/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.S1
public import IsaWitness.ModelIface.Core.P.Model.Closure.Core
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.RL.Defs.Tactic

@[expose] public noncomputable section

/-!
# Closure rules for register locality

`ClosedRL` requires each register read to be determined by the selected agreement.
The locality instance supplies the memory-read lemmas. The closure tactics reuse
`ev_*` and `#prop_gen`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

set_option Elab.async false

namespace IsaWitness.Std.Kit.Closure.RL
set_option autoImplicit false

open IsaWitness.Std.Kit.Closure (St M)

/-- An event that reads no memory. -/
def NotRead : Sail.ConcurrencyInterfaceV1.Event → Prop
  | .memRead .. => False
  | _ => True


section Generic
variable {sameRegs : Regs → Regs → Prop} {P : ∀ {α : Type}, M α → Prop} (C : ClosedRL sameRegs P)
include C

end Generic


end IsaWitness.Std.Kit.Closure.RL
