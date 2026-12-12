/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveByteEvents
public import IsaWitness.Chip.GB10.Ld1bBrPatternResult
public import IsaWitness.Chip.GB10.Ld1bBiPatternResult
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Leak IsaWitness.Std.Exception.SvcDecode
set_option autoImplicit false
set_option maxRecDepth 16000

/-- A recorded read identifies the instruction family on either exit.
On retirement the instruction advances the PC and leaves every GPR intact. -/
theorem gb10_sve_read_observed {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    {va : Option Nat} {size : Nat}
    (observed : (va,size,false) ∈ dataVATraceV3 (eventDelta s final)) :
    (p.key = ld1bBrKey ∨ p.key = ld1bBiKey) ∧
    (final.regs.PSTATE.EL = EL0 →
      final.regs._PC = s.regs._PC + 4#64 ∧ final.regs.gpr = s.regs.gpr) := by
  obtain ⟨_,_,eq,dir⟩ :=
    (gb10_sve_byte_events H matched host wb aligned view p hp hit ok).2 _ observed
  cases eq
  have key : p.key = ld1bBrKey ∨ p.key = ld1bBiKey := dir
  refine ⟨key, fun user => ?_⟩
  simp only [patterns,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exfalso; revert key; decide +kernel
  · exfalso; revert key; decide +kernel
  · exfalso; revert key; decide +kernel
  · exfalso; revert key; decide +kernel
  · have h := gb10_ld1bBr_pattern_result H matched aligned view hit ok user
    exact ⟨h.2.1,h.2.2.1⟩
  · have h := gb10_ld1bBi_pattern_result H matched aligned view hit ok user
    exact ⟨h.2.1,h.2.2.1⟩
  · exfalso; revert key; decide +kernel
  · exfalso; revert key; decide +kernel

end IsaWitness.Chip.GB10
end
