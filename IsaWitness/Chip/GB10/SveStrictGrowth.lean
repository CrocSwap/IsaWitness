/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveCommitStep
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Leak IsaWitness.Std.Exception.SvcDecode
set_option autoImplicit false
set_option maxRecDepth 16000
theorem gb10_sve_strict_growth {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (write : p.key = st1bBrKey ∨ p.key = st1bBiKey) :
    ∀ project : Option Nat → BitVec 64,
    let rows := dataVATraceV3 (eventDelta s final)
    let accesses := rows.map fun row => (row.2.2,project row.1,row.2.1)
    let bytes := accesses.flatMap fun a =>
      (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
    (∀ a ∈ rows.map Prod.fst, ∀ b ∈ rows.map Prod.fst, project a = project b → a = b) →
    ∀ k : Nat, k < bytes.length →
      ∃ va : BitVec 64, bytes.take (k+1) = bytes.take k ++ [(true,va)] ∧
        va ∉ (bytes.take k).map Prod.snd ∧
        ∀ b, ((true,b) ∈ bytes.take (k+1) ∧ (true,b) ∉ bytes.take k) ↔ b = va := by
  intro project rows accesses bytes inj k lt
  obtain ⟨v,head,fresh,step,_⟩ := gb10_sve_commit_step H matched host wb aligned view p hp
    hit ok write project (fun _ => 0) (fun _ => 0) k lt
  have flat : bytes = rows.map (fun row => (row.2.2,project row.1)) :=
    (gb10_sve_byte_cut H matched host wb aligned view p hp hit ok project
      (fun xs n => xs.take n) (fun n => by simp) (fun _ _ _ => rfl)
      (fun _ _ _ _ => rfl) k).2.1
  have hv : some v ∈ rows.map Prod.fst :=
    List.mem_map.mpr ⟨_,List.mem_of_mem_drop (List.mem_of_head? head),rfl⟩
  have absent : project (some v) ∉ (bytes.take k).map Prod.snd := by
    rw [flat,← List.map_take,List.map_map]
    intro h
    obtain ⟨row,hr,e⟩ := List.mem_map.mp h
    have inRows : row.1 ∈ rows.map Prod.fst :=
      List.mem_map.mpr ⟨row,List.mem_of_mem_take hr,rfl⟩
    exact fresh (List.mem_map.mpr ⟨row,hr,inj _ inRows _ hv e⟩)
  refine ⟨_,step,absent,?_⟩
  intro b
  change bytes.take (k+1) = bytes.take k ++ [(true,project (some v))] at step
  rw [step,List.mem_append,List.mem_singleton]
  constructor
  · rintro ⟨h | h,miss⟩
    · contradiction
    · exact (Prod.mk.inj h).2
  · rintro rfl
    exact ⟨.inr rfl,fun h => absent (List.mem_map.mpr ⟨_,h,rfl⟩)⟩

end IsaWitness.Chip.GB10
end
