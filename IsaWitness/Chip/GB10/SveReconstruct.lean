/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveTraceSpan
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
theorem gb10_sve_reconstruct {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    ∀ first rest, dataVATraceV3 (eventDelta s final) = first :: rest →
      let start := BitVec.ofNat 64 (first.1.getD 0)
      let offsets := rest.map (fun row => (BitVec.ofNat 64 (row.1.getD 0) - start).toNat)
      rest = offsets.map (fun i => (some (start + BitVec.ofNat 64 i).toNat,1,first.2.2)) := by
  intro first rest eq
  obtain ⟨base,wr,sub⟩ := gb10_sve_trace_span H matched host wb aligned view p hp hit ok
  rw [eq] at sub
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp (sub.subset (List.mem_cons_self ..))
  dsimp only
  rw [List.map_map]
  conv => lhs; rw [← List.map_id rest]
  apply List.map_congr_left
  intro row hr
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp (sub.subset (List.mem_cons_of_mem _ hr))
  simp only [id_eq,Function.comp_apply,Option.getD,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  rw [BitVec.add_comm _ (_ - _),BitVec.sub_add_cancel]

end IsaWitness.Chip.GB10
end
