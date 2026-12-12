/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveStoreIndex
public import IsaWitness.Chip.GB10.SveLoadDistOrder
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
theorem gb10_sve_load_first_distance {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    final.regs.PSTATE.EL ≠ EL0 → 0 < (dataVATraceV3 (eventDelta s final)).length →
    (p.key = ld1bBrKey ∨ p.key = ld1bBiKey) →
    let rows := dataVATraceV3 (eventDelta s final)
    let addr := fun r : Option Nat × Nat × Bool => BitVec.ofNat 64 (r.1.getD 0)
    ∃ (va : BitVec 64) (u z : State) (d : AccessDescriptor),
      Mem_read va 1 d u = .error (.User (.Error_ExceptionTaken ())) z ∧
      ∃ first tail, rows = first :: tail ∧
        rows.length ≤ (va - addr first).toNat ∧ (va - addr first).toNat ≤ 15 ∧
        (∀ r ∈ tail, (va - addr r).toNat < (va - addr first).toNat) ∧
        ∀ r ∈ rows, (va - addr first).toNat ≤ (va - addr r).toNat → r = first := by
  intro above pos isLoad rows addr
  obtain ⟨va,u,z,d,call,near,order⟩ :=
    gb10_sve_load_dist_order H matched host wb aligned view p hp hit ok above pos isLoad
  refine ⟨va,u,z,d,call,?_⟩
  have h : 0 < rows.length := pos
  have bound := sve_distance_index (fun r => (va - addr r).toNat) rows near order 0 h
  have ord : rows.Pairwise (fun a b => (va - addr b).toNat < (va - addr a).toNat) := order
  have split : rows = rows[0] :: rows.drop 1 := (List.getElem_cons_drop h).symm
  rw [split] at ord
  have strict := (List.pairwise_cons.mp ord).1
  refine ⟨rows[0],rows.drop 1,split,bound.1,bound.2,strict,?_⟩
  intro r hr ge
  rw [split] at hr
  rcases List.mem_cons.mp hr with eq | mem
  · exact eq
  · exact False.elim (Nat.not_lt_of_ge ge (strict r mem))

end IsaWitness.Chip.GB10
end
