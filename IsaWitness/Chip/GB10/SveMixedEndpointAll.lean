/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveMixedSequenceTight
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
theorem gb10_sve_mixed_endpoint_all {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    final.regs.PSTATE.EL ≠ EL0 → 0 < (dataVATraceV3 (eventDelta s final)).length →
    (p.key = st1bBrKey ∨ p.key = st1bBiKey) →
    let rows := dataVATraceV3 (eventDelta s final)
    let addr := fun r : Option Nat × Nat × Bool => BitVec.ofNat 64 (r.1.getD 0)
    ∃ (va : BitVec 64) (u z : State) (d : AccessDescriptor) (byte : BitVec 8),
      Mem_set va 1 d byte u = .error (.User (.Error_ExceptionTaken ())) z ∧
      ∀ (α : Type) (old : BitVec 64 → α) (steps : List (Nat × (BitVec 64 → α))),
        let accesses := rows.map fun q => (q.2.2,addr q,q.2.1)
        let bytes := accesses.flatMap fun a =>
          (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
        let copy := fun (mem : BitVec 64 → α) (op : Nat × (BitVec 64 → α)) (x : BitVec 64) =>
          if (true,x) ∈ bytes.take op.1 then op.2 x else mem x
        steps.Pairwise (fun a b => b.1 < a.1) →
        (∀ a ∈ steps, 0 < a.1 ∧ a.1 ≤ rows.length) →
        steps.length = rows.length →
        ∀ i (hi : i < rows.length), ∃ a ∈ steps, a.1 = i + 1 ∧
          steps.foldl copy old (addr rows[i]) = a.2 (addr rows[i]) ∧
          ∀ b ∈ steps, b.1 = i + 1 → b = a := by
  intro above pos isStore rows addr
  obtain ⟨va,u,z,d,byte,call,tight⟩ :=
    gb10_sve_mixed_sequence_tight H matched host wb aligned view p hp hit ok above pos isStore
  refine ⟨va,u,z,d,byte,call,?_⟩
  intro α old steps accesses bytes copy order bounds size i hi
  obtain ⟨a,ha,ea,value⟩ := tight α old steps order bounds size i hi
  refine ⟨a,ha,ea,value,?_⟩
  intro b hb eb
  obtain ⟨pre,post,rfl⟩ := List.append_of_mem ha
  obtain ⟨_,tail,cross⟩ := List.pairwise_append.mp order
  rcases List.mem_append.mp hb with before | after
  · have lt := cross b before a List.mem_cons_self
    omega
  rcases List.mem_cons.mp after with eq | h
  · exact eq
  have lt := (List.pairwise_cons.mp tail).1 b h
  omega

end IsaWitness.Chip.GB10
end
