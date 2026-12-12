/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveByteEvents
public import IsaWitness.Chip.GB10.SveDataSize
public import IsaWitness.Chip.GB10.SveFullTraceRetires
public import IsaWitness.Chip.GB10.SveCycleUnique
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Cycle.OutcomeDefs
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Leak IsaWitness.Std.Exception.SvcDecode
set_option autoImplicit false
set_option maxRecDepth 16000
theorem gb10_sve_cycle_footprint {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    let rows := dataVATraceV3 (eventDelta s final)
    let size := (rows.map fun row => row.2.1).sum
    size = rows.length ∧ size ≤ 16 ∧ (rows.map Prod.fst).Nodup ∧
      (final.regs.PSTATE.EL ≠ EL0 → size ≤ 15) ∧
      (size = 16 → final.regs.PSTATE.EL = EL0 ∧ cycleA64Word s = some w ∧
        final.regs._PC = s.regs._PC + 4#64) := by
  dsimp only
  obtain ⟨bound,bytes⟩ := gb10_sve_byte_events H matched host wb aligned view p hp hit ok
  obtain ⟨_,uniq,_⟩ := gb10_sve_cycle_unique H matched host wb aligned view p hp hit ok
  obtain ⟨strict,full⟩ := gb10_sve_full_trace_retires H matched host wb aligned view p hp hit ok
  have size := sve_data_size_eq (rows := dataVATraceV3 (eventDelta s final)) (by
    intro row hr
    obtain ⟨_,_,rfl,_⟩ := bytes row hr
    rfl)
  rw [size]
  refine ⟨rfl,bound,uniq,fun above => Nat.le_of_lt_succ (strict above),fun h => ?_⟩
  obtain ⟨user,obs,pc,_⟩ := full h
  exact ⟨user,obs,pc⟩

end IsaWitness.Chip.GB10
end
