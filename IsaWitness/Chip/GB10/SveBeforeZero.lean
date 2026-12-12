/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveTraceDistance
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
theorem gb10_sve_before_zero {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    {before after : List (Option Nat × Nat × Bool)} {dir : Bool}
    (splitRows : dataVATraceV3 (eventDelta s final) = before ++ (some 0,1,dir) :: after) :
    (∀ row ∈ before, ∃ va : Nat, row = (some va,1,dir) ∧ 2^64 - 15 ≤ va ∧ va < 2^64) ∧
    (∀ row ∈ after, ∃ va : Nat, row = (some va,1,dir) ∧ 1 ≤ va ∧ va ≤ 15) := by
  obtain ⟨start,wr,sub⟩ := gb10_sve_trace_span H matched host wb aligned view p hp hit ok
  have order := gb10_sve_trace_distance H matched host wb aligned view p hp hit ok
  rw [splitRows] at order sub
  have zero := sub.subset (List.mem_append_right before (List.mem_cons_self ..))
  obtain ⟨i,_,eq⟩ := List.mem_map.mp zero
  have same : wr = dir := (Prod.mk.inj (Prod.mk.inj eq).2).2
  subst wr
  obtain ⟨_,tail,between⟩ := List.pairwise_append.mp order
  constructor
  · intro row mem
    have d := between row mem _ (List.mem_cons_self ..)
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp (sub.subset (List.mem_append_left _ mem))
    have bound := (start + BitVec.ofInt 64 j).isLt
    simp only [Option.getD,BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.toNat_sub,BitVec.toNat_ofNat] at d
    exact ⟨_,rfl,by omega,bound⟩
  · intro row mem
    have d := (List.pairwise_cons.mp tail).1 row mem
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp
      (sub.subset (List.mem_append_right before (List.mem_cons_of_mem _ mem)))
    have bound := (start + BitVec.ofInt 64 j).isLt
    simp only [Option.getD,BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.toNat_sub,BitVec.toNat_ofNat] at d
    exact ⟨_,rfl,by omega,by omega⟩

end IsaWitness.Chip.GB10
end
