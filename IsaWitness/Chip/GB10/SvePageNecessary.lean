/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SvePageAligned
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
theorem gb10_sve_page_necessary {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    {u v : Nat}
    (left : some u ∈ (dataVATraceV3 (eventDelta s final)).map Prod.fst)
    (right : some v ∈ (dataVATraceV3 (eventDelta s final)).map Prod.fst)
    (cross : u / 4096 ≠ v / 4096) :
    ∃ (va : Nat) (dir : Bool),
      (dataVATraceV3 (eventDelta s final)).head? = some (some va,1,dir) ∧
        4080 < va % 4096 := by
  obtain ⟨start,wr,sub⟩ := gb10_sve_trace_span H matched host wb aligned view p hp hit ok
  obtain ⟨va,head⟩ : ∃ va : Nat,
      (dataVATraceV3 (eventDelta s final)).head? = some (some va,1,wr) := by
    cases e : dataVATraceV3 (eventDelta s final) with
    | nil => simp [e] at left
    | cons a rest =>
      rw [e] at sub
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp (sub.subset (List.mem_cons_self ..))
      exact ⟨_,rfl⟩
  refine ⟨va,wr,head,Nat.lt_of_not_ge ?_⟩
  intro safe
  have same := gb10_sve_page_aligned H matched host wb aligned view p hp hit ok head safe
  have page (k : Nat) (mem : some k ∈ (dataVATraceV3 (eventDelta s final)).map Prod.fst) :
      k / 4096 = va / 4096 := by
    obtain ⟨row,hrow,eq⟩ := List.mem_map.mp mem
    obtain ⟨addr,rfl,_,_,pg⟩ := same row hrow
    cases Option.some.inj eq
    exact pg
  exact cross ((page u left).trans (page v right).symm)

end IsaWitness.Chip.GB10
end
