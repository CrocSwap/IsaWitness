/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveNearestStore
public import IsaWitness.Chip.GB10.SveStoreNoRead
public import IsaWitness.Chip.GB10.SveByteCut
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
theorem gb10_sve_line_alias {real : Type} [SailReal real]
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
    let line := fun a : BitVec 64 => BitVec.ofNat 64 (a.toNat / 64)
    let accesses := rows.map fun r => (r.2.2,line (addr r),r.2.1)
    let bytes := accesses.flatMap fun a =>
      (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
    ∃ (va : BitVec 64) (u z : State) (d : AccessDescriptor) (byte : BitVec 8), ∃ pre last,
      Mem_set va 1 d byte u = .error (.User (.Error_ExceptionTaken ())) z ∧
      rows = pre ++ [last] ∧
      ((true,line va) ∈ bytes ↔ (addr last).toNat / 64 = va.toNat / 64) := by
  intro above pos store rows addr line accesses bytes
  obtain ⟨va,u,z,d,byte,pre,last,call,decomp,near,closest⟩ :=
    gb10_sve_nearest_store H matched host wb aligned view p hp hit ok above pos store
  refine ⟨va,u,z,d,byte,pre,last,call,decomp,?_⟩
  have flat : bytes = rows.map (fun r => (r.2.2,line (addr r))) :=
    (gb10_sve_byte_cut H matched host wb aligned view p hp hit ok
      (fun a => line (BitVec.ofNat 64 (a.getD 0))) (fun xs n => xs.take n)
      (fun n => by simp) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) 0).2.1
  change rows = pre ++ [last] at decomp
  have mem : last ∈ rows := by rw [decomp]; exact List.mem_append_right _ List.mem_cons_self
  rw [flat]
  constructor
  · intro seen
    obtain ⟨r,hr,e⟩ := List.mem_map.mp seen
    have same : line (addr r) = line va := congrArg Prod.snd e
    have eq : (addr r).toNat / 64 = va.toNat / 64 := by
      have h := congrArg BitVec.toNat same
      have small (a : BitVec 64) : a.toNat / 64 < 2^64 := by omega
      simpa only [line,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (small _)] using h
    have a : (va - addr r).toNat ≤ 15 := (near r hr).2
    have b : (va - addr last).toNat ≤ 15 := (near last mem).2
    rw [decomp,List.mem_append,List.mem_singleton] at hr
    rcases hr with earlier | rfl
    · have lt : (va - addr last).toNat < (va - addr r).toNat := closest r earlier
      simp only [BitVec.toNat_sub] at a b lt
      omega
    · exact eq
  · intro eq
    have dir : last.2.2 = true := by
      obtain ⟨_,h⟩ := gb10_sve_store_only H matched host wb aligned view p hp hit ok store last mem
      rw [h]
    exact List.mem_map.mpr ⟨last,mem,Prod.ext dir (congrArg (BitVec.ofNat 64) eq)⟩

end IsaWitness.Chip.GB10
end
