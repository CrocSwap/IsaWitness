/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveExceptionRows
public import IsaWitness.Chip.GB10.Ld1bBrEvents
public import IsaWitness.Chip.GB10.Ld1bBiEvents
public import IsaWitness.Chip.GB10.St1bBrInitialEvents
public import IsaWitness.Chip.GB10.St1bBiSpEvents
public import IsaWitness.Std.Forms.Sve.St1bBi.Encode
import all IsaWitness.Std.Forms.Sve.St1bBr.Body
import all IsaWitness.Std.Forms.Sve.St1bBi.Body
import all IsaWitness.Std.Forms.Sve.St1bBi.Fields
import all IsaWitness.Std.Forms.Sve.St1bBr.Fields
public import IsaWitness.Chip.GB10.SveDataObserved
public import IsaWitness.Chip.GB10.SvePatternFootprint
public import IsaWitness.Chip.GB10.SveFetchWB
public import IsaWitness.Chip.GB10.SveGb10Length
public import IsaWitness.Chip.GB10.Ld1bBrErrorEvents
public import IsaWitness.Chip.GB10.St1bBrErrorEvents
public import IsaWitness.Chip.GB10.Ld1bBiDecodeErrorEvents
public import IsaWitness.Chip.GB10.St1bBiDecodeErrorEvents
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
public import IsaWitness.Chip.GB10.SveFetchMatch
public import IsaWitness.Chip.GB10.SveScalarEvents
public import IsaWitness.Chip.GB10.DupEvents
public import IsaWitness.Chip.GB10.SveCountErrorEvents
public import IsaWitness.Chip.GB10.DupErrorEvents
public import IsaWitness.Chip.GB10.PtrueErrorEvents
public import IsaWitness.Chip.GB10.SveCycleEvents
import all IsaWitness.Std.Cycle.OutcomeDefs
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Leak IsaWitness.Std.Exception.SvcDecode
set_option autoImplicit false
set_option maxRecDepth 16000

/-- On GB10 the selected SVE patterns issue at most sixteen one-byte
data accesses per cycle. The key determines the direction of every row,
including on partial completion and exception entry. -/
theorem gb10_sve_byte_events {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    let tr := dataVATraceV3 (eventDelta s final)
    tr.length ≤ 16 ∧ ∀ row ∈ tr, ∃ va wr, row = (some va,1,wr) ∧
      (if wr then p.key = st1bBrKey ∨ p.key = st1bBiKey
       else p.key = ld1bBrKey ∨ p.key = ld1bBiKey) := by
  by_cases user : final.regs.PSTATE.EL = EL0
  case neg => exact gb10_sve_exception_rows H matched host wb aligned view p hp hit ok user
  dsimp only
  by_cases empty : dataVATraceV3 (eventDelta s final) = []
  · rw [empty]; simp
  have key := (gb10_sve_data_observed H matched host aligned view p hp hit ok empty).2.2.1
  simp only [patterns,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exfalso; revert key; decide +kernel
  · exfalso; revert key; decide +kernel
  · exfalso; revert key; decide +kernel
  · exfalso; revert key; decide +kernel
  · obtain ⟨_,_,x,_,_,tr⟩ := gb10_ld1bBr_events H matched aligned view host wb hit ok user
    rw [tr]
    constructor
    · rw [List.length_map]
      apply Nat.le_trans (List.length_filter_le _ _)
      rw [List.length_range',gb10_sve_length matched]
      decide +kernel
    · intro row hr
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hr
      exact ⟨_,false,rfl,.inl rfl⟩
  · obtain ⟨_,_,x,_,ptr,_,tr⟩ := gb10_ld1bBi_events H matched aligned view host wb hit ok user
    rw [tr]
    constructor
    · rw [List.length_map]
      apply Nat.le_trans (List.length_filter_le _ _)
      rw [List.length_range',gb10_sve_length matched]
      decide +kernel
    · intro row hr
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hr
      exact ⟨_,false,rfl,.inr rfl⟩
  · obtain ⟨_,_,_,x,_,_,tr⟩ := gb10_st1bBr_initial_events H matched host wb aligned view hit ok user
    rw [tr]
    constructor
    · rw [List.length_map]
      apply Nat.le_trans (List.length_filter_le _ _)
      rw [List.length_range',gb10_sve_length matched]
      have sizes : ∀ k : BitVec 2, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide +kernel
      unfold Forms.Sve.St1bBr.lanes Forms.Sve.St1bBr.width
      rcases sizes x.size with h | h | h | h <;> rw [h] <;> decide +kernel
    · intro row hr
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hr
      exact ⟨_,true,rfl,.inl rfl⟩
  · obtain ⟨x,word⟩ := Forms.Sve.St1bBi.encode_onto w hit
    have tr := (gb10_st1bBi_sp_events H matched aligned view hit host wb ok user x word).2
    rw [tr]
    constructor
    · rw [List.length_map]
      apply Nat.le_trans (List.length_filter_le _ _)
      rw [List.length_range',gb10_sve_length matched]
      have sizes : ∀ k : BitVec 2, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide +kernel
      unfold Forms.Sve.St1bBi.lanes Forms.Sve.St1bBi.width
      rcases sizes x.size with h | h | h | h <;> rw [h] <;> decide +kernel
    · intro row hr
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hr
      exact ⟨_,true,rfl,.inr rfl⟩

end IsaWitness.Chip.GB10
end
