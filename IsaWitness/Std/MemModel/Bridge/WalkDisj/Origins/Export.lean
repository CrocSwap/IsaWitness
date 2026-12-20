/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.Pred
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.TopPC
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.SveLdff1
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Export
public import IsaWitness.Std.MemModel.Bridge.ExecRun
public import IsaWitness.Cycle.Interface.MachinePrimitives

@[expose] public noncomputable section
/-!
# D2731 / D2752 / D2753 / D2754 / D2758 / D2759 (`Origins/Export.lean`): EL0 event-origin export

IW 1c event-origin supplier for `IsaWitness.Std.Cycle.machineTop` (Option B layering:
zero `IsaWitness.ModelIface.*` internal/export imports in `memmodel-bridge`; `OriginsSupply`
is discharged in `IsaWitness.Release.Export.OriginsTop`):

* `Origins.Pred` (re-exported publicly with exposed bodies): `OriginTranslateKind`,
  `OriginInScope`, `OriginRegsEq`, `inOriginBank64`/`128`/`32`/`2`/`Int`/`Bool`/`Signal`,
  `OriginControls` (zero `noMTE`), `TakenMem`, `OEL0`, `OTT`, `OFF`, `Orig`, `hwISA_origins_of_orig`.
* Re-exports `takenInv_reads_eq` under `IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins`.
* `orig_topLevel_oel0Fetch`: `Orig OEL0Fetch OTT (__TopLevel ())` (D2758/D2782), plugging
  `GenX.ArmFull.Functions.ExecuteA64` into `TopPC.orig_topLevel_fetch`.
* `machineTop_hwISA_origins_supply`: `HwISA` event-origin theorem for `machineTop` conditional
  only on `OriginsSupply` (discharged in `Release`) and D2782's `NoGICFetch s (Register._PC.get s0.regs)`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Closure (M St)
open IsaWitness.Std.MemModel.Bridge
open IsaWitness.Std.MemModel.Bridge.WalkDisj
open IsaWitness.ModelIface.Arch.Interface.OriginsSupply

set_option autoImplicit false

namespace IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins

export IsaWitness.Std.MemModel.Bridge.WalkDisj (takenInv_reads_eq)

/-- Definitional lift of `Orig OEL0 OTT` from `__TopLevel` to `IsaWitness.Std.Cycle.machineTop real`. -/
theorem machineTop_origins (real : Type) [SailReal real]
    (hTop : Orig OEL0 OTT (__TopLevel (real := real) () : M Unit)) :
    Orig OEL0 OTT (IsaWitness.Std.Cycle.machineTop real) :=
  hTop

/-- **1c conditional export**: for a `machineTop` cycle under `HwISA` starting from EL0 state `s0`
with register agreement `OriginRegsEq pre.regs s0.regs`, `OriginControls s`, and `ReadDescDisj s`
at `s = { pre with mem := x.mem }`, every byte touched by a classified event in `x.log` is
EL0-readable (`ClsTouchesEl0`) and every valued TTW write targets an EL0 translation-walk byte
(`TTWWritesInWalk`), conditional on `hTop : Orig OEL0 OTT (__TopLevel ())`. -/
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

/-- **D2758 / D2782**: full `__TopLevel` origins theorem from `OEL0Fetch` (`OriginsSupply ∧ OEL0 ∧ NoGICFetch`),
closing `ExecuteA64` with `GenX.ArmFull.Functions.ExecuteA64`. -/
theorem orig_topLevel_oel0Fetch (real : Type) [SailReal real] :
    Orig OEL0Fetch OTT (__TopLevel (real := real) () : M Unit) :=
  orig_topLevel_fetch GenX.ArmFull.Functions.ExecuteA64

open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Cycle
  IsaWitness.Std.MemModel.Bridge.Thread in
/-- **D2758 / D2782**: `HwISA` event-origin theorem for `machineTop`, taking `OriginsSupply`
(discharged in `IsaWitness.Release.Export.OriginsTop`) and D2782's `NoGICFetch` at `s0.regs._PC`. -/
theorem machineTop_hwISA_origins_supply (real : Type) [SailReal real]
    (hSup : OriginsSupply)
    {x : HwTrace} {pre s0 : St} {m' : Mem}
    (h : HwISA (IsaWitness.Std.Cycle.machineTop real) x s0 m')
    (hregs : OriginRegsEq pre.regs s0.regs)
    (hctrl : OriginControls { pre with mem := x.mem })
    (hdis : ReadDescDisj { pre with mem := x.mem })
    (hNoGIC : NoGICFetch { pre with mem := x.mem } (Register._PC.get s0.regs)) :
    ClsTouchesEl0 { pre with mem := x.mem } x.log ∧
    TTWWritesInWalk { pre with mem := x.mem } x.log := by
  let s : State := { pre with mem := x.mem }
  let u : State := { s0 with mem := m' }
  have hA : OEL0Fetch s s.mem u := ⟨⟨hSup, hctrl, hdis, hregs, takenMem_refl s⟩, hNoGIC⟩
  have hside : Side armCls u.mem s.mem (newEvents u (IsaWitness.Std.Cycle.machineTop real u)) := by
    have hlog : newEvents u (IsaWitness.Std.Cycle.machineTop real u) = x.log := h.1
    rw [hlog]
    exact h.2.2
  have ⟨hres, _, _⟩ := (orig_topLevel_oel0Fetch real).2 s s.mem u hA hside
  have hlog : newEvents u (IsaWitness.Std.Cycle.machineTop real u) = x.log := h.1
  rwa [hlog] at hres

end IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins
