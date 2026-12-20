/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.InRange.Cone.C017
public import IsaWitness.Std.MemModel.Bridge.ExecRun
public import IsaWitness.Cycle.Interface.MachinePrimitives
public noncomputable section
/-!
# Every logged memory access of a machine cycle lies below `2 ^ 64` (D2687)

`#ir_direct_check` checks that every monadic function of the call order of `__TopLevel` (but the
`inlineOK` ones, proved at each call site) has its generated `InRange.Gen` lemma. `machineTop` is
then proved the same way, and:
* `machineTop_inRangeLog`: every event the cycle `machineTop real` logs satisfies `Thread.InRange`;
* `hwISA_inRange`: under `HwISA`, every event of the trace's log does;
* `machineTop_hwISA_inRange`: the two together, the `hrange` hypothesis of `ExecRun`/`ExecIface`
  for the cycle.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open IsaWitness.Std.Kit.Closure (M St)
open IsaWitness.Std.MemModel.Bridge

set_option Elab.async false
set_option maxRecDepth 100000
set_option autoImplicit false

#ir_direct_check ArmFull.Functions.__TopLevel 11721
#ir_direct_range IsaWitness.Std.Cycle.machineTop 0 100000

namespace IsaWitness.Std.MemModel.Bridge.InRange

/-- Every event the machine cycle logs lies below `2 ^ 64`, from any state. -/
theorem machineTop_inRangeLog (real : Type) [SailReal real] :
    InRangeLog (IsaWitness.Std.Cycle.machineTop real) :=
  Gen.IsaWitness.Std.Cycle.machineTop real

/-- Under `HwISA`, every event of the trace's log lies below `2 ^ 64`. -/
theorem hwISA_inRange {α : Type} {p : M α} (hp : InRangeLog p) {x : HwTrace} {s0 : St}
    {m' : Mem} (h : HwISA p x s0 m') : ∀ e ∈ x.log, Thread.InRange e := by
  intro e he
  rw [← h.1] at he
  exact hp.2 _ e he

/-- The `hrange` hypothesis of `ExecRun`/`ExecIface` for a machine cycle under `HwISA`. -/
theorem machineTop_hwISA_inRange (real : Type) [SailReal real] {x : HwTrace} {s0 : St}
    {m' : Mem} (h : HwISA (IsaWitness.Std.Cycle.machineTop real) x s0 m') :
    ∀ e ∈ x.log, Thread.InRange e :=
  hwISA_inRange (machineTop_inRangeLog real) h

end IsaWitness.Std.MemModel.Bridge.InRange
