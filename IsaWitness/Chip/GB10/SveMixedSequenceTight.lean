/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveMixedSequenceEndpoint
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
theorem gb10_sve_mixed_sequence_tight {real : Type} [SailReal real]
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
          steps.foldl copy old (addr rows[i]) = a.2 (addr rows[i]) := by
  intro above pos isStore rows addr
  obtain ⟨va,u,z,d,byte,call,endpoint⟩ :=
    gb10_sve_mixed_sequence_endpoint H matched host wb aligned view p hp hit ok above pos isStore
  refine ⟨va,u,z,d,byte,call,?_⟩
  intro α old steps accesses bytes copy order bounds size i hi
  have hits : i + 1 ∈ steps.map Prod.fst := by
    apply Classical.byContradiction
    intro miss
    have uniq : (steps.map Prod.fst).Nodup := by
      rw [List.Nodup,List.pairwise_map]
      exact order.imp fun h => Nat.ne_of_gt h
    have nd : ((i+1) :: steps.map Prod.fst).Nodup := List.nodup_cons.mpr ⟨miss,uniq⟩
    have incl : (i+1) :: steps.map Prod.fst ⊆ List.range' 1 rows.length := by
      intro j hj
      rw [List.mem_range'_1]
      rcases List.mem_cons.mp hj with rfl | h
      · omega
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
      have := bounds a ha
      omega
    have := nd.length_le_of_subset incl
    rw [List.length_cons,List.length_map,List.length_range'] at this
    omega
  obtain ⟨a,ha,eq⟩ := List.mem_map.mp hits
  exact ⟨a,ha,eq,endpoint α old steps order a ha (bounds a ha).1 i hi eq.symm⟩

end IsaWitness.Chip.GB10
end
