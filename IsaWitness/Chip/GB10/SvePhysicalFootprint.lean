/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveCycleFootprint
public import IsaWitness.Chip.GB10.SvePatternPhysical
import all IsaWitness.Std.Cycle.OutcomeDefs
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate
set_option maxRecDepth 14000
open IsaWitness.Std.Leak
theorem gb10_sve_physical_footprint {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0)
    {pa : Nat} {u : Option LeafUpdate} {b0 b1 b2 b3 : BitVec 8}
    (translated : okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa,u))
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (h0 : (applyUpdate c.ee s.mem u).get? pa = some b0)
    (h1 : (applyUpdate c.ee s.mem u).get? (pa + 1) = some b1)
    (h2 : (applyUpdate c.ee s.mem u).get? (pa + 2) = some b2)
    (h3 : (applyUpdate c.ee s.mem u).get? (pa + 3) = some b3)
    (word : w = BitVec.append (BitVec.append (BitVec.append b3 b2) b1) b0)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    let rows := dataVATraceV3 (eventDelta s final)
    let size := (rows.map fun row => row.2.1).sum
    size = rows.length ∧ size ≤ 16 ∧ (rows.map Prod.fst).Nodup ∧
      (final.regs.PSTATE.EL ≠ EL0 → size ≤ 15) ∧
      (size = 16 → final.regs.PSTATE.EL = EL0 ∧ cycleA64Word s = some w ∧
        final.regs._PC = s.regs._PC + 4#64) := by
  have view := (sve_pattern_physical H aligned w).mpr ⟨pa,u,b0,b1,b2,b3,translated,h0,h1,h2,h3,word⟩
  exact gb10_sve_cycle_footprint H matched host wb aligned view p hp hit ok

end IsaWitness.Chip.GB10
end
