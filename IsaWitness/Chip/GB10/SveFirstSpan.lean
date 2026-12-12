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
theorem gb10_sve_first_span {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    {head : Option Nat × Nat × Bool} {tail : List (Option Nat × Nat × Bool)}
    (eq : dataVATraceV3 (eventDelta s final) = head :: tail) :
    ∃ (first : BitVec 64) (wr : Bool), head = (some first.toNat,1,wr) ∧
      ∀ row ∈ dataVATraceV3 (eventDelta s final), ∃ i : Nat, i < 16 ∧
        row = (some (first + BitVec.ofNat 64 i).toNat,1,wr) := by
  have dist := gb10_sve_trace_distance H matched host wb aligned view p hp hit ok
  obtain ⟨start,wr,span⟩ := gb10_sve_trace_span H matched host wb aligned view p hp hit ok
  rw [eq] at dist span ⊢
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp (span.subset List.mem_cons_self)
  let first := start + BitVec.ofInt 64 i
  refine ⟨first,wr,rfl,?_⟩
  intro row mem
  rcases List.mem_cons.mp mem with rfl | later
  · exact ⟨0,by decide,by simp [first]⟩
  have near := (List.pairwise_cons.mp dist).1 row later
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp (span.subset mem)
  let addr := start + BitVec.ofInt 64 j
  simp only [Option.getD,BitVec.ofNat_toNat,BitVec.setWidth_eq] at near
  refine ⟨(addr - first).toNat,Nat.lt_succ_of_le near.2,?_⟩
  rw [BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.add_comm first,BitVec.sub_add_cancel]

end IsaWitness.Chip.GB10
end
