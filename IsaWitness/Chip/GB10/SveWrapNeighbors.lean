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
theorem gb10_sve_wrap_neighbors {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    {a b : Option Nat × Nat × Bool}
    (ha : a ∈ dataVATraceV3 (eventDelta s final)) (hb : b ∈ dataVATraceV3 (eventDelta s final))
    (high : a.1 = some (2^64 - 1)) (low : b.1 = some 0) :
    ∃ pre post, dataVATraceV3 (eventDelta s final) = pre ++ a :: b :: post := by
  have dist := gb10_sve_trace_distance H matched host wb aligned view p hp hit ok
  obtain ⟨pre,tail,eq⟩ := List.append_of_mem ha
  rw [eq] at hb dist
  obtain ⟨_,pairs,cross⟩ := List.pairwise_append.mp dist
  rcases List.mem_append.mp hb with before | after
  · have bad := cross b before a List.mem_cons_self
    simp only [low,high,Option.getD,BitVec.toNat_sub,BitVec.toNat_ofNat] at bad
    omega
  rcases List.mem_cons.mp after with same | later
  · rw [same,high] at low
    contradiction
  obtain ⟨middle,post,split⟩ := List.append_of_mem later
  rw [split] at pairs eq
  cases middle with
  | nil => exact ⟨pre,post,eq⟩
  | cons x xs =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp pairs
    have ax := first x List.mem_cons_self
    have xb := (List.pairwise_append.mp rest).2.2 x List.mem_cons_self b List.mem_cons_self
    simp only [high,low,Option.getD,BitVec.toNat_sub,BitVec.toNat_ofNat] at ax xb
    omega

end IsaWitness.Chip.GB10
end
