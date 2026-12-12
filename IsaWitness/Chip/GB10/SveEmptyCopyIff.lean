/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveReadPrefixMem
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
theorem gb10_sve_empty_copy_iff {real : Type} [SailReal real]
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
    ∀ n : Nat,
      let inert := ∀ mem new : BitVec 64 → BitVec 8,
        (fun va => if (true,va) ∈ bytes.take n then new va else mem va) = mem
      (inert ↔ ∀ va, (true,va) ∉ bytes.take n) ∧
      (inert ↔ bytes.take n = [] ∨ p.key = ld1bBrKey ∨ p.key = ld1bBiKey) := by
  intro project accesses bytes n inert
  have iffNoWrite : inert ↔ ∀ va, (true,va) ∉ bytes.take n := by
    constructor
    · intro eq va wrote
      have impossible := congrFun (eq (fun _ => 0) (fun _ => 1)) va
      simp [wrote] at impossible
    · intro none mem new
      funext va
      exact ite_eq_right (none va)
  refine ⟨iffNoWrite,?_⟩
  constructor
  · intro eq
    by_cases empty : bytes.take n = []
    · exact Or.inl empty
    right
    obtain ⟨⟨wr,va⟩,mem⟩ := List.exists_mem_of_ne_nil _ empty
    cases wr
    case true => exact False.elim (iffNoWrite.mp eq va mem)
    have read : (false,va) ∈ bytes := List.mem_of_mem_take mem
    obtain ⟨a,ha,part⟩ := List.mem_flatMap.mp read
    obtain ⟨row,hr,rfl⟩ := List.mem_map.mp ha
    obtain ⟨_,_,same⟩ := List.mem_map.mp part
    have bit : row.2.2 = false := (Prod.mk.inj same).1
    obtain ⟨_,wr,rfl,key⟩ := (gb10_sve_byte_events H matched host wb aligned view p hp hit ok).2 row hr
    change wr = false at bit
    subst wr
    exact key
  · rintro (empty | load)
    · exact iffNoWrite.mpr (by simp [empty])
    exact gb10_sve_read_prefix_mem H matched host wb aligned view p hp hit ok load project n (BitVec 8)

end IsaWitness.Chip.GB10
end
