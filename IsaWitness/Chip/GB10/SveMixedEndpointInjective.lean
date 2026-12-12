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
theorem gb10_sve_mixed_endpoint_injective {real : Type} [SailReal real]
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
      ∀ (α : Type) (old old₂ : BitVec 64 → α) (steps other : List (Nat × α)),
        let accesses := rows.map fun q => (q.2.2,addr q,q.2.1)
        let bytes := accesses.flatMap fun a =>
          (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
        let copy := fun (mem : BitVec 64 → α) (op : Nat × (BitVec 64 → α)) (x : BitVec 64) =>
          if (true,x) ∈ bytes.take op.1 then op.2 x else mem x
        let constOp := fun p : Nat × α => (p.1,fun _ : BitVec 64 => p.2)
        steps.Pairwise (fun a b => b.1 < a.1) →
        (∀ a ∈ steps, 0 < a.1 ∧ a.1 ≤ rows.length) →
        steps.map Prod.fst = other.map Prod.fst →
        (steps.map constOp).foldl copy old = (other.map constOp).foldl copy old₂ →
        steps = other := by
  intro above pos isStore rows addr
  obtain ⟨va,u,z,d,byte,call,law⟩ :=
    gb10_sve_mixed_sequence_endpoint H matched host wb aligned view p hp hit ok above pos isStore
  refine ⟨va,u,z,d,byte,call,?_⟩
  intro α old old₂ steps other accesses bytes copy constOp desc valid cuts same
  have desc₂ : other.Pairwise (fun a b => b.1 < a.1) := by
    have h : (steps.map Prod.fst).Pairwise (fun a b => b < a) := List.pairwise_map.mpr desc
    rw [cuts] at h
    exact List.pairwise_map.mp h
  have length : steps.length = other.length := by
    simpa only [List.length_map] using congrArg List.length cuts
  apply List.ext_getElem length
  intro i hi hj
  have cut : steps[i].1 = other[i].1 := by
    have h := congrArg (fun l => l[i]?) cuts
    simpa [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj] using h
  apply Prod.ext cut
  obtain ⟨positive,bound⟩ := valid steps[i] (List.getElem_mem ..)
  let j := steps[i].1 - 1
  have hj' : j < rows.length := by unfold j; omega
  have last : j+1 = steps[i].1 := by unfold j; omega
  have a : (steps.map constOp).foldl copy old (addr rows[j]) = steps[i].2 :=
    law α old _ (List.pairwise_map.mpr desc) (constOp steps[i])
      (List.mem_map_of_mem (List.getElem_mem ..)) positive j hj' last
  have b : (other.map constOp).foldl copy old₂ (addr rows[j]) = other[i].2 :=
    law α old₂ _ (List.pairwise_map.mpr desc₂) (constOp other[i])
      (List.mem_map_of_mem (List.getElem_mem ..)) (show 0 < other[i].1 by omega) j hj' (last.trans cut)
  exact a.symm.trans ((congrFun same _).trans b)

end IsaWitness.Chip.GB10
end
