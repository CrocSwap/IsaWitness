/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Cone.C017
public import IsaWitness.Std.MemModel.Bridge.ExecRun
public import IsaWitness.Cycle.Interface.MachinePrimitives
public noncomputable section
/-!
# D2702 1c(i): Every valued `AK_ttw` write of a machine cycle has a matching `AK_ttw` read in the same log or targets `GIC_BASE`

`#wr_direct_check` verifies that every monadic function of the call order of `__TopLevel`
(except the 3 `inlineOK` leaves `PhysMemRead`, `PhysMemWrite`, `MemSingleNF_read`, proved at each
call site; `AArch64_MemSwapTableDesc` is proved by the one hand lemma in `SwapDesc.lean` / `C001`)
has its `WalkDisj.Gen` lemma. `machineTop` is then proved the same way, giving:
* `machineTop_ttwWriteReadLog`: every run of `machineTop real` satisfies `TTWWriteReadOrGIC`;
* `hwISA_ttwWriteReadOrGIC` / `machineTop_hwISA_ttwWriteReadOrGIC`: under `HwISA`, every valued
  `AK_ttw` write in `x.log` either has a matching `AK_ttw` read at the same `(pa, n)` in `x.log`,
  or targets `GIC_BASE`;
* `machineTop_hwISA_ttwWriteRead`: excluding `GIC_BASE` (non-MMIO descriptors), every valued
  `AK_ttw` write in `x.log` has a matching `AK_ttw` read at the exact same `(pa, n)` in `x.log`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open IsaWitness.Std.Kit.Closure (M St)
open IsaWitness.Std.MemModel.Bridge

set_option Elab.async false
set_option maxRecDepth 100000
set_option autoImplicit false

#wr_direct_check ArmFull.Functions.__TopLevel 11722
#wr_direct_range IsaWitness.Std.Cycle.machineTop 0 100000

namespace IsaWitness.Std.MemModel.Bridge.WalkDisj

/-- Every run of the machine cycle satisfies `TTWWriteReadOrGIC`, from any state. -/
theorem machineTop_ttwWriteReadLog (real : Type) [SailReal real] :
    TTWWriteReadLog (IsaWitness.Std.Cycle.machineTop real) :=
  Gen.IsaWitness.Std.Cycle.machineTop real

/-- Under `HwISA`, every valued `AK_ttw` write in `x.log` either has a matching `AK_ttw` read
at the exact same `(pa, n)` in `x.log`, or targets `GIC_BASE`. -/
theorem hwISA_ttwWriteReadOrGIC {α : Type} {p : M α} (hp : TTWWriteReadLog p)
    {x : HwTrace} {s0 : St} {m' : Mem} (h : HwISA p x s0 m') :
    TTWWriteReadOrGIC x.log := by
  rw [← h.1]
  exact hp.2 _

/-- For a machine cycle under `HwISA`: every valued `AK_ttw` write in `x.log` either has a
matching `AK_ttw` read at `(pa, n)` in `x.log`, or targets `GIC_BASE`. -/
theorem machineTop_hwISA_ttwWriteReadOrGIC (real : Type) [SailReal real]
    {x : HwTrace} {s0 : St} {m' : Mem}
    (h : HwISA (IsaWitness.Std.Cycle.machineTop real) x s0 m') :
    TTWWriteReadOrGIC x.log :=
  hwISA_ttwWriteReadOrGIC (machineTop_ttwWriteReadLog real) h

/-- For a machine cycle under `HwISA` with no `GIC_BASE` descriptor writes: every valued `AK_ttw`
write in `x.log` has a matching `AK_ttw` read at the exact same `(pa, n)` in `x.log`. -/
theorem machineTop_hwISA_ttwWriteRead (real : Type) [SailReal real]
    {x : HwTrace} {s0 : St} {m' : Mem}
    (h : HwISA (IsaWitness.Std.Cycle.machineTop real) x s0 m')
    (hnoGIC : ∀ pa n va v tag,
      Sail.ConcurrencyInterfaceV1.Event.memWrite pa n va (.AK_ttw ()) (some v) tag ∈ x.log →
      pa >>> 16 ≠ ArmFull.Functions.GIC_BASE.toNat) :
    TTWWriteRead x.log :=
  ttwWriteRead_of_noGIC (machineTop_hwISA_ttwWriteReadOrGIC real h) hnoGIC

end IsaWitness.Std.MemModel.Bridge.WalkDisj
