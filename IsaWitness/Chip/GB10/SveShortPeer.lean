/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SvePeerVisibleBound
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
theorem gb10_sve_short_peer {real : Type} [SailReal real]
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
    ∀ (peer : List (Bool × BitVec 64)) (n : Nat) (payload : BitVec 64 → BitVec 8),
    let after := fun value va => if (true,va) ∈ peer.take n then payload va else probe value va
    (peer.take n).length < min k rows.length →
      ∃ va, (true,va) ∉ peer.take n ∧ after 0 va ≠ after 1 va := by
  intro rows accesses bytes before k probe peer n payload after shorter
  let covered := (peer.take n).map Prod.snd
  let maskAll := fun value va => if va ∈ covered then payload va else probe value va
  have force : maskAll 0 = maskAll 1 → min k rows.length ≤ covered.length :=
    (gb10_sve_peer_visible_bound H matched host wb aligned view p hp hit ok store before k covered payload).2.2.2
  apply Classical.byContradiction
  intro none
  have eq : maskAll 0 = maskAll 1 := by
    funext va
    by_cases h : va ∈ covered
    · simp only [maskAll,ite_eq_left h]
    have absent : (true,va) ∉ peer.take n := fun mem => h (List.mem_map.mpr ⟨_,mem,rfl⟩)
    have same : after 0 va = after 1 va := Classical.byContradiction fun ne => none ⟨va,absent,ne⟩
    simpa only [maskAll,after,ite_eq_right h,ite_eq_right absent] using same
  have bound := force eq
  unfold covered at bound
  rw [List.length_map] at bound
  exact Nat.not_lt_of_ge bound shorter

end IsaWitness.Chip.GB10
end
