/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.Export.Origins
public import IsaWitness.ModelIface.Arch.Export.OriginsSupply

public section
/-!
# D2758 / D2782: Unconditional `__TopLevel` / `machineTop` EL0 event-origin export

Instantiates `Origins.Export.orig_topLevel_oel0Fetch` and `Origins.Export.machineTop_hwISA_origins_supply`
with `ModelIface.Arch.Export.OriginsSupply.originsSupply` in `Release` (Option B layering:
`memmodel-bridge` stays free of `ModelIface` internal/export imports; `Release` composes both exports).

Rest only on D2782's accepted all-alts `NoGICFetch s (Register._PC.get u.regs)` hypothesis (0 `sorry`,
0 `noMTE`, standard axioms `[propext, Classical.choice, Quot.sound]`).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Closure (M St)
open IsaWitness.Std.MemModel.Bridge
open IsaWitness.Std.MemModel.Bridge.WalkDisj
open IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins

namespace IsaWitness.Release.Export.OriginsTop
set_option autoImplicit false

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
variable [IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]

/-- **D2758 / D2782**: unconditional `Orig` theorem for `ArmFull.Functions.__TopLevel` from EL0
with D2782's `NoGICFetch` at `u.regs._PC` (`OriginsSupply` discharged). -/
theorem orig_topLevel_noGIC (real : Type) [SailReal real] :
    Orig (fun s m u => OEL0 s m u ∧ NoGICFetch s (Register._PC.get u.regs)) OTT
      (__TopLevel (real := real) () : M Unit) :=
  orig_weaken _ (orig_topLevel_oel0Fetch real)
    (fun _ _ _ ⟨h0, hng⟩ => ⟨⟨IsaWitness.ModelIface.Arch.Export.OriginsSupply.originsSupply, h0⟩, hng⟩)
    (oimp_refl OTT)

/-- **D2758 / D2782**: unconditional `HwISA` event-origin theorem for `IsaWitness.Std.Cycle.machineTop`
with `OriginsSupply` discharged, taking only D2782's `NoGICFetch` at `s0.regs._PC`. -/
theorem machineTop_hwISA_origins (real : Type) [SailReal real]
    {x : HwTrace} {pre s0 : St} {m' : Mem}
    (h : HwISA (IsaWitness.Std.Cycle.machineTop real) x s0 m')
    (hregs : OriginRegsEq pre.regs s0.regs)
    (hctrl : OriginControls { pre with mem := x.mem })
    (hdis : ReadDescDisj { pre with mem := x.mem })
    (hNoGIC : NoGICFetch { pre with mem := x.mem } (Register._PC.get s0.regs)) :
    ClsTouchesEl0 { pre with mem := x.mem } x.log ∧
    TTWWritesInWalk { pre with mem := x.mem } x.log :=
  machineTop_hwISA_origins_supply real
    IsaWitness.ModelIface.Arch.Export.OriginsSupply.originsSupply
    h hregs hctrl hdis hNoGIC

end IsaWitness.Release.Export.OriginsTop
