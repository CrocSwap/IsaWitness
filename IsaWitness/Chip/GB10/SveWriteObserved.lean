/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveByteEvents
public import IsaWitness.Chip.GB10.SvePatternWrites
public import IsaWitness.Chip.GB10.SvePatternGpr
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors

public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate

set_option maxRecDepth 16000

open Leak
set_option maxHeartbeats 1000000

theorem gb10_sve_write_observed {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    {va : Option Nat} {size : Nat}
    (mem : (va,size,true) ∈ dataVATraceV3 (eventDelta s final)) :
    (p.key = st1bBrKey ∨ p.key = st1bBiKey) ∧ final.regs.gpr = s.regs.gpr := by
  obtain ⟨_,wr,e,key⟩ := (gb10_sve_byte_events H matched host wb aligned view p hp hit ok).2 _ mem
  have dir : true = wr := congrArg (fun r => r.2.2) e
  rw [← dir] at key
  refine ⟨key,?_⟩
  by_cases user : final.regs.PSTATE.EL = EL0
  · have frame := (gb10_sve_pattern_writes H matched aligned view p hp hit ok user).1
    apply Vector.ext
    intro i hi
    apply Classical.byContradiction
    intro h
    have cnt := (frame ⟨i,hi⟩ h).1
    change p.key = st1bBrKey ∨ p.key = st1bBiKey at key
    rcases key with h | h <;> rw [h] at cnt <;> revert cnt <;> decide +kernel
  · exact gb10_sve_pattern_gpr H matched aligned view p hp hit ok user

end IsaWitness.Chip.GB10
end
