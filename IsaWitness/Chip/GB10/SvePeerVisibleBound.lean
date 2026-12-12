/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveProbeCardinality
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate

set_option maxRecDepth 16000

open Leak
open scoped List
theorem gb10_sve_peer_visible_bound {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (store : p.key = st1bBrKey ∨ p.key = st1bBiKey) :
    let rows := dataVATraceV3 (eventDelta s final)
    let accesses := rows.map fun row => (row.2.2,BitVec.ofNat 64 (row.1.getD 0),row.2.1)
    let bytes := accesses.flatMap fun a =>
      (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
    ∀ (before : BitVec 64 → BitVec 8) (k : Nat),
    let probe := fun (value : BitVec 8) va =>
      if (true,va) ∈ bytes.take k then value else before va
    let written := (bytes.take k).map Prod.snd
    ∀ (covered : List (BitVec 64)) (payload : BitVec 64 → BitVec 8),
    let after := fun value va => if va ∈ covered then payload va else probe value va
    let visible := written.filter fun va => decide (va ∉ covered)
    visible.Nodup ∧
      (∀ va, va ∈ visible ↔ after 0 va ≠ after 1 va) ∧
      min k rows.length - covered.length ≤ visible.length ∧
      (after 0 = after 1 → min k rows.length ≤ covered.length) := by
  intro rows accesses bytes before k probe written covered payload after visible
  obtain ⟨unique,size,seen,_⟩ := gb10_sve_probe_cardinality H matched host wb aligned view p hp hit ok store before k
  change written.Nodup at unique
  change written.length = min k rows.length at size
  have exactSet (va) : va ∈ visible ↔ after 0 va ≠ after 1 va := by
    have spec : va ∈ written ↔ probe 0 va ≠ probe 1 va := seen va
    by_cases h : va ∈ covered <;> simp [visible,after,h,spec]
  have sub : written ⊆ visible ++ covered := by
    intro va mem
    by_cases h : va ∈ covered
    · exact List.mem_append.mpr (.inr h)
    exact List.mem_append.mpr (.inl (List.mem_filter.mpr ⟨mem,decide_eq_true h⟩))
  have bound := unique.length_le_of_subset sub
  rw [List.length_append,size] at bound
  refine ⟨unique.filter _,exactSet,by omega,?_⟩
  intro eq
  have empty : visible = [] := by
    apply Classical.byContradiction
    intro nonempty
    obtain ⟨va,h⟩ := List.exists_mem_of_ne_nil _ nonempty
    exact (exactSet va).mp h (congrFun eq va)
  simpa [empty] using bound

end IsaWitness.Chip.GB10
end
