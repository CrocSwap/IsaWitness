/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveCutFootprint
public import IsaWitness.Chip.GB10.SveFullTraceRetires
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
theorem gb10_sve_max_pending {real : Type} [SailReal real]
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
    let commit := fun (before newMem : BitVec 64 → BitVec 8) (n : Nat) (va : BitVec 64) =>
      if (true,va) ∈ bytes.take n then newMem va else before va
    ∀ before newMem k (changed : List (BitVec 64)), k < bytes.length →
      changed.Nodup → changed.length = 15 →
      (∀ va ∈ changed, commit before newMem k va ≠ before va) →
      k = 15 ∧ bytes.length = 16 ∧ (p.key = st1bBrKey ∨ p.key = st1bBiKey) ∧
      final.regs.PSTATE.EL = EL0 ∧ final.regs._PC = s.regs._PC + 4#64 := by
  intro project accesses bytes commit before newMem k changed strict unique count diff
  obtain ⟨bound,touched⟩ := gb10_sve_cut_footprint H matched host wb aligned view p hp hit ok
    project before newMem k changed unique diff
  have flat : bytes = (dataVATraceV3 (eventDelta s final)).map (fun row => (row.2.2,project row.1)) :=
    (gb10_sve_byte_cut H matched host wb aligned view p hp hit ok project
      (fun xs n => xs.take n) (fun n => by simp) (fun _ _ _ => rfl)
      (fun _ _ _ _ => rfl) k).2.1
  obtain ⟨lim,rows⟩ := gb10_sve_byte_events H matched host wb aligned view p hp hit ok
  have len := congrArg List.length flat
  rw [List.length_map] at len
  have full : (dataVATraceV3 (eventDelta s final)).length = 16 := by omega
  obtain ⟨user,_,pc,_⟩ := (gb10_sve_full_trace_retires H matched host wb aligned view p hp hit ok).2 full
  refine ⟨by omega,by omega,?_,user,pc⟩
  obtain ⟨va,hv⟩ := List.exists_mem_of_ne_nil changed (by intro e; simp [e] at count)
  have mem : (true,va) ∈ bytes := List.take_subset k bytes (touched va hv).1
  rw [flat] at mem
  obtain ⟨r,hr,eq⟩ := List.mem_map.mp mem
  obtain ⟨addr,wr,rfl,key⟩ := rows r hr
  have dir : wr = true := congrArg Prod.fst eq
  subst wr
  exact key

end IsaWitness.Chip.GB10
end
