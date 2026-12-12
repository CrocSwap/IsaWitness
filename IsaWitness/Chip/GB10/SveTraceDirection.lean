/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveByteEvents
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

theorem gb10_sve_trace_direction {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (nonempty : dataVATraceV3 (eventDelta s final) ≠ []) :
    ∃ wr : Bool,
      (if wr then p.key = st1bBrKey ∨ p.key = st1bBiKey
       else p.key = ld1bBrKey ∨ p.key = ld1bBiKey) ∧
      (∀ row ∈ dataVATraceV3 (eventDelta s final), ∃ va, row = (some va,1,wr)) ∧
      ∀ other : Bool, (∀ row ∈ dataVATraceV3 (eventDelta s final), row.2.2 = other) → other = wr := by
  have rows := (gb10_sve_byte_events H matched host wb aligned view p hp hit ok).2
  obtain ⟨first,mem⟩ := List.exists_mem_of_ne_nil _ nonempty
  obtain ⟨a,wr,eq,key⟩ := rows first mem
  refine ⟨wr,key,?_,?_⟩
  · intro row h
    obtain ⟨b,dir,e,k⟩ := rows row h
    have same : dir = wr := by
      cases dir <;> cases wr <;> try rfl
      all_goals
        simp only [Bool.false_eq_true,ite_false,ite_true] at k key
        rcases k with hk | hk <;> rw [hk] at key <;> revert key <;> decide +kernel
    exact ⟨b,by rw [e,same]⟩
  · intro other h
    have dir := h first mem
    rw [eq] at dir
    exact dir.symm

end IsaWitness.Chip.GB10
end
