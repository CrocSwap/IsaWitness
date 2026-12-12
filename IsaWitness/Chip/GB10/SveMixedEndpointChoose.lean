/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveMixedSequenceEndpoint
public import IsaWitness.Chip.GB10.SveStorePrefixMem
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
theorem gb10_sve_mixed_endpoint_choose {real : Type} [SailReal real]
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
      ∀ (α : Type) (cuts : List Nat) (desired : Nat → α),
        let accesses := rows.map fun q => (q.2.2,addr q,q.2.1)
        let bytes := accesses.flatMap fun a =>
          (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
        let copy := fun (mem : BitVec 64 → α) (op : Nat × (BitVec 64 → α)) (x : BitVec 64) =>
          if (true,x) ∈ bytes.take op.1 then op.2 x else mem x
        cuts.Pairwise (fun a b => b < a) →
        (∀ k ∈ cuts, 0 < k ∧ k ≤ rows.length) →
        ∃ steps : List (Nat × (BitVec 64 → α)),
          steps.map Prod.fst = cuts ∧
          (∀ op ∈ steps, ∀ x, op.2 x = desired op.1) ∧
          ∀ (old : BitVec 64 → α) k, k ∈ cuts →
            ∃ h : k - 1 < rows.length, steps.foldl copy old (addr rows[k-1]) = desired k := by
  intro above pos isStore rows addr
  obtain ⟨va,u,z,d,byte,call,law⟩ :=
    gb10_sve_mixed_sequence_endpoint H matched host wb aligned view p hp hit ok above pos isStore
  refine ⟨va,u,z,d,byte,call,?_⟩
  intro α cuts desired accesses bytes copy order valid
  let make := fun k : Nat => (k,fun _ : BitVec 64 => desired k)
  have desc : (cuts.map make).Pairwise (fun a b => b.1 < a.1) :=
    List.pairwise_map.mpr order
  refine ⟨cuts.map make,?_,?_,?_⟩
  · simp [List.map_map,Function.comp_def,make]
  · intro op h x
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp h
    rfl
  · intro old k hk
    obtain ⟨positive,bound⟩ := valid k hk
    have hi : k - 1 < rows.length := by omega
    have endpoint : k - 1 + 1 = k := by omega
    exact ⟨hi,law α old (cuts.map make) desc (make k) (List.mem_map.mpr ⟨k,hk,rfl⟩)
      positive (k-1) hi endpoint⟩

end IsaWitness.Chip.GB10
end
