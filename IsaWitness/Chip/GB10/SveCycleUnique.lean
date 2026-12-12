/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveDataObserved
public import IsaWitness.Chip.GB10.Ld1bBrNoDup
public import IsaWitness.Chip.GB10.Ld1bBiNoDup
public import IsaWitness.Chip.GB10.St1bBrNoDup
public import IsaWitness.Chip.GB10.St1bBiNoDup
public import IsaWitness.Chip.GB10.Ld1bBrFaultUnique
public import IsaWitness.Chip.GB10.Ld1bBiAboveUnique
public import IsaWitness.Chip.GB10.St1bBrFaultUnique
public import IsaWitness.Chip.GB10.St1bBiFaultUnique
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
theorem gb10_sve_cycle_unique {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    let rows := dataVATraceV3 (eventDelta s final)
    rows.Nodup ∧ (rows.map Prod.fst).Nodup ∧
      (∀ va : Nat, (rows.map Prod.fst).count (some va) ≤ 1) ∧ ∀ row, rows.count row ≤ 1 := by
  dsimp only
  by_cases empty : dataVATraceV3 (eventDelta s final) = []
  · simp [empty]
  have key := (gb10_sve_data_observed H matched host aligned view p hp hit ok empty).2.2.1
  simp only [patterns,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exfalso; revert key; decide +kernel
  · exfalso; revert key; decide +kernel
  · exfalso; revert key; decide +kernel
  · exfalso; revert key; decide +kernel
  · by_cases user : final.regs.PSTATE.EL = EL0
    · exact gb10_ld1bBr_nodup H matched aligned view host wb hit ok user
    · exact gb10_ld1bBr_fault_unique H matched aligned view host wb hit ok user
  · by_cases user : final.regs.PSTATE.EL = EL0
    · exact gb10_ld1bBi_nodup H matched aligned view host wb hit ok user
    · obtain ⟨_,a,b,c,d,_⟩ := gb10_ld1bBi_above_unique H matched aligned view host wb hit ok user
      exact ⟨a,b,c,d⟩
  · by_cases user : final.regs.PSTATE.EL = EL0
    · exact gb10_st1bBr_nodup H matched aligned view host wb hit ok user
    · exact (gb10_st1bBr_fault_unique H matched aligned view host wb hit ok user).2
  · by_cases user : final.regs.PSTATE.EL = EL0
    · exact gb10_st1bBi_nodup H matched aligned view hit host wb ok user
    · exact gb10_st1bBi_fault_unique H matched aligned view host wb hit ok user

end IsaWitness.Chip.GB10
end
