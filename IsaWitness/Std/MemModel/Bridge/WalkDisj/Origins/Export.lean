/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.Pred
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Export
public import IsaWitness.Std.MemModel.Bridge.ExecRun
public import IsaWitness.Cycle.Interface.MachinePrimitives

@[expose] public noncomputable section
/-!
# D2731 / D2752 / D2753 / D2754 / D2759 (`Origins/Export.lean`): EL0 event-origin export

Conditional IW 1c event-origin supplier for `IsaWitness.Std.Cycle.machineTop` (Option B layering:
zero `IsaWitness.ModelIface.*` imports in `memmodel-bridge`):

* `Origins.Pred` (re-exported publicly with exposed bodies): `OriginTranslateKind`,
  `OriginInScope` (exact 14 field names and types of `InScopeV2`, built purely from
  `Arch.Interface.Translate` + `ArmFull`), `OriginRegsEq` (including `edscr_hde` and all 273
  `implementedLocs` bools), `inOriginBank64`/`128`/`32`/`2`/`Int`/`Bool`/`Signal`,
  `OriginControls` (zero `noMTE`; all 9 disabled features verified `some false` on all GB10 cores),
  `TakenMem`, `OEL0`, `OTT`, `OFF`, `Orig`, `hwISA_origins_of_orig`.
* Re-exports `takenInv_reads_eq` under `IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins`.
* `machineTop_origins` (definitional) and `machineTop_hwISA_origins`: take the still-OPEN
  hypothesis `hTop : Orig OEL0 OTT (ArmFull.Functions.__TopLevel (real := real) () : M Unit)`
  explicitly (distinct from D2743 `hTop_el0`, which proves `ZP`), and derive
  `ClsTouchesEl0 s x.log ∧ TTWWritesInWalk s x.log` at `s = { pre with mem := x.mem }` with zero
  `AdequateSail` and zero `m' = x.mem` dependence.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Closure (M St)
open IsaWitness.Std.MemModel.Bridge
open IsaWitness.Std.MemModel.Bridge.WalkDisj

set_option autoImplicit false

namespace IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins

export IsaWitness.Std.MemModel.Bridge.WalkDisj (takenInv_reads_eq)

/-- Definitional lift of the still-OPEN `Orig OEL0 OTT` hypothesis from `__TopLevel` to
`IsaWitness.Std.Cycle.machineTop real`. -/
theorem machineTop_origins (real : Type) [SailReal real]
    (hTop : Orig OEL0 OTT (__TopLevel (real := real) () : M Unit)) :
    Orig OEL0 OTT (IsaWitness.Std.Cycle.machineTop real) :=
  hTop

/-- **1c conditional export**: for a `machineTop` cycle under `HwISA` starting from EL0 state `s0`
with register agreement `OriginRegsEq pre.regs s0.regs`, `OriginControls s`, and `ReadDescDisj s`
at `s = { pre with mem := x.mem }`, every byte touched by a classified event in `x.log` is
EL0-readable (`ClsTouchesEl0`) and every valued TTW write targets an EL0 translation-walk byte
(`TTWWritesInWalk`), with zero `AdequateSail` and zero `m' = x.mem` dependence, conditional on
the still-OPEN `hTop : Orig OEL0 OTT (__TopLevel (real := real) () : M Unit)`. -/
theorem machineTop_hwISA_origins (real : Type) [SailReal real]
    (hTop : Orig OEL0 OTT (__TopLevel (real := real) () : M Unit))
    {x : HwTrace} {pre s0 : St} {m' : Mem}
    (h : HwISA (IsaWitness.Std.Cycle.machineTop real) x s0 m')
    (hregs : OriginRegsEq pre.regs s0.regs)
    (hctrl : OriginControls { pre with mem := x.mem })
    (hdis : ReadDescDisj { pre with mem := x.mem }) :
    ClsTouchesEl0 { pre with mem := x.mem } x.log ∧
    TTWWritesInWalk { pre with mem := x.mem } x.log :=
  hwISA_origins_of_orig (machineTop_origins real hTop) h hregs hctrl hdis

end IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins
