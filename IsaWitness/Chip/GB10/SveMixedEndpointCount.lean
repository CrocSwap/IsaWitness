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
theorem gb10_sve_mixed_endpoint_count {real : Type} [SailReal real]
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
      ∀ (α : Type) [DecidableEq α] (old : BitVec 64 → α) (steps : List (Nat × (BitVec 64 → α))),
        let accesses := rows.map fun q => (q.2.2,addr q,q.2.1)
        let bytes := accesses.flatMap fun a =>
          (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
        let copy := fun (mem : BitVec 64 → α) (op : Nat × (BitVec 64 → α)) (x : BitVec 64) =>
          if (true,x) ∈ bytes.take op.1 then op.2 x else mem x
        steps.Pairwise (fun a b => b.1 < a.1) →
        (∀ a ∈ steps, 0 < a.1 ∧ a.1 ≤ rows.length) →
        let endpoints := steps.map fun op => ((rows.map addr)[op.1 - 1]?).getD 0
        let result := steps.foldl copy old
        let changes := endpoints.filter fun x => decide (result x ≠ old x)
        changes.length ≤ steps.length ∧ steps.length ≤ rows.length ∧
        changes.length ≤ rows.length := by
  intro above pos isStore rows addr
  obtain ⟨va,u,z,d,byte,call,_⟩ :=
    gb10_sve_mixed_sequence_endpoint H matched host wb aligned view p hp hit ok above pos isStore
  refine ⟨va,u,z,d,byte,call,?_⟩
  intro α inst old steps accesses bytes copy order valid endpoints result changes
  have count (ops : List (Nat × (BitVec 64 → α))) (k : Nat)
      (desc : ops.Pairwise (fun a b => b.1 < a.1))
      (bounded : ∀ a ∈ ops, 0 < a.1 ∧ a.1 ≤ k) : ops.length ≤ k := by
    induction ops generalizing k with
    | nil => simp
    | cons a rest ih =>
      obtain ⟨lt,tail⟩ := List.pairwise_cons.mp desc
      have cap := bounded a List.mem_cons_self
      have rem := ih (a.1 - 1) tail (fun b hb =>
        ⟨(bounded b (List.mem_cons_of_mem _ hb)).1, Nat.le_sub_one_of_lt (lt b hb)⟩)
      rw [List.length_cons]
      omega
  have small : changes.length ≤ endpoints.length := List.length_filter_le _ _
  have short : changes.length ≤ steps.length := by simpa [endpoints] using small
  have cap := count steps rows.length order valid
  exact ⟨short,cap,Nat.le_trans short cap⟩
end IsaWitness.Chip.GB10
end
