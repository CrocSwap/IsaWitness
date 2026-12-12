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
theorem gb10_sve_mixed_endpoint_unique {real : Type} [SailReal real]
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
        let endpoint := fun op : Nat × (BitVec 64 → α) =>
          if h : op.1 - 1 < rows.length then addr rows[op.1 - 1] else va
        steps.Pairwise (fun a b => b.1 < a.1) →
        (∀ op ∈ steps, 0 < op.1 ∧ op.1 ≤ rows.length) →
        (steps.map endpoint).Nodup ∧
        ∀ op ∈ steps, steps.foldl copy old (endpoint op) = op.2 (endpoint op) := by
  intro above pos isStore rows addr
  obtain ⟨va,u,z,d,byte,call,law⟩ :=
    gb10_sve_mixed_sequence_endpoint H matched host wb aligned view p hp hit ok above pos isStore
  refine ⟨va,u,z,d,byte,call,?_⟩
  intro α old steps accesses bytes copy endpoint order valid
  have trace : rows.Pairwise (fun x y =>
      0 < (addr y - addr x).toNat ∧ (addr y - addr x).toNat ≤ 15) :=
    gb10_sve_trace_distance H matched host wb aligned view p hp hit ok
  constructor
  · rw [List.Nodup,List.pairwise_map,List.pairwise_iff_getElem]
    intro i j hi hj lt eq
    have desc := List.pairwise_iff_getElem.mp order i j hi hj lt
    have a := valid steps[i] (List.getElem_mem hi)
    have b := valid steps[j] (List.getElem_mem hj)
    have ia : steps[i].1 - 1 < rows.length := by omega
    have ib : steps[j].1 - 1 < rows.length := by omega
    have gap := (List.pairwise_iff_getElem.mp trace _ _ ib ia (by omega)).1
    have same : addr rows[steps[i].1 - 1] = addr rows[steps[j].1 - 1] := by
      simpa only [endpoint,ia,ib,↓reduceDIte] using eq
    rw [same,BitVec.sub_self] at gap
    contradiction
  · intro op mem
    have lim := valid op mem
    have h : op.1 - 1 < rows.length := by omega
    simp only [endpoint,h,↓reduceDIte]
    exact law α old steps order op mem lim.1 _ h (by omega)

end IsaWitness.Chip.GB10
end
