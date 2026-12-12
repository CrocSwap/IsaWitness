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
theorem gb10_sve_mixed_endpoint_edit {real : Type} [SailReal real]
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
        ∀ a ∈ steps, ∀ i (hi : i < rows.length), i + 1 = a.1 →
          let x := addr rows[i]
          ∀ value : α, value ≠ a.2 x →
            let edit := fun b : Nat × (BitVec 64 → α) =>
              (b.1,fun y => if b.1 = a.1 ∧ y = x then value else b.2 y)
            (steps.map edit).foldl copy old x = value ∧
              (steps.map edit).foldl copy old x ≠ steps.foldl copy old x := by
  intro above pos isStore rows addr
  obtain ⟨va,u,z,d,byte,call,law⟩ :=
    gb10_sve_mixed_sequence_endpoint H matched host wb aligned view p hp hit ok above pos isStore
  refine ⟨va,u,z,d,byte,call,?_⟩
  intro α old steps accesses bytes copy order a mem i hi last x value diff edit
  have desc : (steps.map edit).Pairwise (fun a b => b.1 < a.1) :=
    List.pairwise_map.mpr order
  have positive : 0 < a.1 := by omega
  have original : steps.foldl copy old x = a.2 x := law α old steps order a mem positive i hi last
  have changed : (steps.map edit).foldl copy old x = (edit a).2 x :=
    law α old (steps.map edit) desc (edit a) (List.mem_map_of_mem mem) positive i hi last
  have hitAt : (edit a).2 x = value := ite_eq_left ⟨rfl,rfl⟩
  rw [changed,hitAt,original]
  exact ⟨rfl,diff⟩

end IsaWitness.Chip.GB10
end
