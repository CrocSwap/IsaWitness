/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveFirstSpan
public import IsaWitness.Chip.GB10.SvePageOrder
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
theorem gb10_sve_page_tail {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    {head : Option Nat × Nat × Bool} {tail : List (Option Nat × Nat × Bool)}
    (eq : dataVATraceV3 (eventDelta s final) = head :: tail) :
    let start := head.1.getD 0
    ((dataVATraceV3 (eventDelta s final)).filter fun row =>
      row.1.getD 0 / 4096 == start / 4096).length ≤ 4096 - start % 4096 := by
  intro start
  obtain ⟨first,wr,h,span⟩ := gb10_sve_first_span H matched host wb aligned view p hp hit ok eq
  have hs : start = first.toNat := by unfold start; rw [h]; rfl
  have nodup := (gb10_sve_page_order H matched host wb aligned view p hp hit ok).2.1
  let rows := (dataVATraceV3 (eventDelta s final)).filter fun row => row.1.getD 0 / 4096 == start / 4096
  have sub : rows.Sublist (dataVATraceV3 (eventDelta s final)) := List.filter_sublist
  have unique := nodup.sublist (sub.map Prod.fst)
  have cover : rows.map Prod.fst ⊆ (List.range' start (4096 - start % 4096)).map some := by
    intro va mem
    obtain ⟨row,hr,rfl⟩ := List.mem_map.mp mem
    obtain ⟨seen,block⟩ := List.mem_filter.mp hr
    obtain ⟨i,lt,rfl⟩ := span row seen
    have same := eq_of_beq block
    change (first + BitVec.ofNat 64 i).toNat / 4096 = start / 4096 at same
    refine List.mem_map.mpr ⟨_,List.mem_range'_1.mpr ?_,rfl⟩
    rw [BitVec.toNat_add,BitVec.toNat_ofNat] at same ⊢
    have bound := first.isLt
    omega
  simpa only [List.length_map,List.length_range'] using unique.length_le_of_subset cover

end IsaWitness.Chip.GB10
end
