/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveHistoryMask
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
theorem gb10_sve_pair_loss {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    ∀ project : Option Nat → BitVec 64,
    let accesses := (dataVATraceV3 (eventDelta s final)).map fun row =>
      (row.2.2,project row.1,row.2.1)
    let bytes := accesses.flatMap fun a =>
      (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
    let commit := fun (xs : List (Bool × BitVec 64)) (before newMem : BitVec 64 → BitVec 8)
        (n : Nat) (va : BitVec 64) =>
      if (true,va) ∈ xs.take n then newMem va else before va
    ∀ (m : Nat) (before low high : BitVec 64 → BitVec 8),
      (∀ va, low va ≠ high va) →
      ∀ (a b : List (Bool × BitVec 64)) (i j : Nat) (u v : BitVec 64 → BitVec 8),
      let after := fun payload => commit b (commit a (commit bytes before payload m) u i) v j
      ∀ hidden : List (BitVec 64), hidden.Nodup →
      (∀ va ∈ hidden, commit bytes before low m va ≠ commit bytes before high m va ∧
        after low va = after high va) →
      hidden.length ≤ min i a.length + min j b.length := by
  intro project accesses bytes commit m before low high sep a b i j u v after hidden unique lost
  have mask := (gb10_sve_history_mask H matched host wb aligned view p hp hit ok
    project m before low high sep [(a,i,u),(b,j,v)]).2
  have incl : hidden ⊆ (a.take i ++ b.take j).map Prod.snd := by
    intro va h
    obtain ⟨different,same⟩ := lost va h
    have written : (true,va) ∈ bytes.take m := by
      apply Classical.byContradiction
      intro miss
      exact different (by simp [commit,miss])
    obtain ⟨peer,hp,hit⟩ := (mask va written).mp same
    apply List.mem_map.mpr
    refine ⟨(true,va),List.mem_append.mpr ?_,rfl⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl
    · exact Or.inl hit
    · exact Or.inr hit
  have bound := unique.length_le_of_subset incl
  rw [List.length_map,List.length_append,List.length_take,List.length_take] at bound
  exact bound

end IsaWitness.Chip.GB10
end
