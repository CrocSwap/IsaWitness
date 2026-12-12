/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveTraceSpan
public import IsaWitness.Chip.GB10.SveTraceDistance
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Leak IsaWitness.Std.Exception.SvcDecode
set_option autoImplicit false
set_option maxRecDepth 16000
open Forms.Sve
open scoped List
theorem gb10_sve_page_order {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    (dataVATraceV3 (eventDelta s final)).length ≤ 16 ∧
    ((dataVATraceV3 (eventDelta s final)).map Prod.fst).Nodup ∧
    ∃ (page : Nat) (wr : Bool) (left right : List (Option Nat × Nat × Bool)),
      page < 2 ^ 52 ∧ dataVATraceV3 (eventDelta s final) = left ++ right ∧
      (∀ row ∈ left, ∃ va : Nat, row = (some va,1,wr) ∧ va / 4096 = page) ∧
      (∀ row ∈ right, ∃ va : Nat, row = (some va,1,wr) ∧ va / 4096 = (page + 1) % 2 ^ 52) := by
  obtain ⟨start,wr,span⟩ := gb10_sve_trace_span H matched host wb aligned view p hp hit ok
  refine ⟨?_,?_,?_⟩
  · simpa using span.length_le
  · apply List.pairwise_map.mpr
    have dist := gb10_sve_trace_distance H matched host wb aligned view p hp hit ok
    refine dist.imp ?_
    intro a b near eq
    have pos := near.1
    rw [eq,BitVec.sub_self] at pos
    exact Nat.lt_irrefl 0 pos
  let k := min 16 (4096 - start.toNat % 4096)
  have split : List.range' 0 16 = List.range' 0 k ++ List.range' k (16 - k) := by
    have h := List.range'_append_1 (s := 0) (m := k) (n := 16 - k)
    rw [Nat.zero_add,Nat.add_sub_of_le (Nat.min_le_left _ _)] at h
    exact h.symm
  rw [split,List.map_append] at span
  obtain ⟨left,right,eq,l,r⟩ := List.sublist_append_iff.mp span
  have limit := start.isLt
  have small (i : Nat) (hi : i < 16) : (BitVec.ofInt 64 i).toNat = i := by
    rw [BitVec.toNat_ofInt,Int.emod_eq_of_lt (by omega) (by exact_mod_cast (show i < 2 ^ 64 by omega))]
    rfl
  refine ⟨start.toNat / 4096,wr,left,right,by omega,eq,?_,?_⟩
  · intro row hr
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (l.subset hr)
    have lt : i < k := by simpa using (List.mem_range'_1.mp hi).2
    refine ⟨_,rfl,?_⟩
    unfold k at lt
    rw [BitVec.toNat_add,small i (by omega)]
    omega
  · intro row hr
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (r.subset hr)
    obtain ⟨lo,lt⟩ := List.mem_range'_1.mp hi
    refine ⟨_,rfl,?_⟩
    unfold k at lo lt
    rw [BitVec.toNat_add,small i (by omega)]
    omega

end IsaWitness.Chip.GB10
end
