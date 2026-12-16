/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Summary.GicMono.Rules
import IsaWitness.ModelIface.Summary.GicMono.Link.M0004

/-!
# [X] `ModelIface.Summary.Export.GicPendingMono`: `__TopLevel` `__GIC_Pending` monotonicity (O16)

Proves unconditionally that every run of `ArmFull.Functions.__TopLevel ()` either clears
`__GIC_Pending` to `none` or leaves it unchanged (`__GIC_Pending` is never set to `some _`
inside `__TopLevel`: `SetInterruptRequestLevel` is only called under `__CycleEnd`, outside
`__TopLevel`, and the only reachable writer `__GIC_AcknowledgeInterrupt` writes `none`).
-/

@[expose] public section
namespace IsaWitness.ModelIface.Summary.Export.GicPendingMono
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Summary.GicMono
set_option autoImplicit false

theorem topLevel_gicPendingMono_all {real : Type} [SailReal real] :
    GicPendingMono (__TopLevel (real := real) () : SailM Unit) :=
  okL.ArmFull.Functions.__TopLevel ()

theorem topLevel_gicPendingMono {real : Type} [SailReal real] {s t : St}
    (h : (__TopLevel (real := real) () : SailM Unit) s = .ok () t) :
    Register.__GIC_Pending.get t.regs = none ∨
    Register.__GIC_Pending.get t.regs = Register.__GIC_Pending.get s.regs := by
  have hm := topLevel_gicPendingMono_all (real := real) s
  rw [h] at hm
  exact hm

end IsaWitness.ModelIface.Summary.Export.GicPendingMono
