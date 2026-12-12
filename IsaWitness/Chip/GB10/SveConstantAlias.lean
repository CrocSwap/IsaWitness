/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveByteCut
public import IsaWitness.Chip.GB10.SveStorePrefixMem
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors

public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate

set_option maxRecDepth 16000

open Leak
set_option maxHeartbeats 1000000

theorem gb10_sve_constant_alias {α : Type} {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (store : p.key = st1bBrKey ∨ p.key = st1bBiKey)
    (target : BitVec 64) (old new : BitVec 64 → α) (m n : Nat) (hm : 0 < m) (hn : 0 < n) :
    let rows := dataVATraceV3 (eventDelta s final)
    let accesses := rows.map fun row => (row.2.2,target,row.2.1)
    let bytes := accesses.flatMap fun a =>
      (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
    let copy := fun k (x : BitVec 64) => if (true,x) ∈ bytes.take k then new x else old x
    copy m = copy n ∧
    ((bytes.take m).length = (bytes.take n).length ↔ min m rows.length = min n rows.length) ∧
    (m < n → n ≤ rows.length → (bytes.take m).length < (bytes.take n).length) := by
  intro rows accesses bytes copy
  have flat : bytes = rows.map (fun row => (row.2.2,target)) :=
    (gb10_sve_byte_cut H matched host wb aligned view p hp hit ok (fun _ => target)
      (fun xs i => xs.take i) (by intro i; simp) (by intros; rfl) (by intros; rfl) m).2.1
  have size : bytes.length = rows.length := by rw [flat,List.length_map]
  refine ⟨?_,by rw [List.length_take,List.length_take,size],?_⟩
  · funext x
    have atTarget (k : Nat) (hk : 0 < k) : (true,x) ∈ bytes.take k ↔ rows ≠ [] ∧ target = x := by
      have eq : (true,x) ∈ bytes.take k ↔ x ∈ (rows.take k).map (fun _ => target) :=
        (gb10_sve_store_prefix_mem H matched host wb aligned view p hp hit ok store
          (fun _ => target) old new k x).1
      rw [eq]
      cases k with
      | zero => omega
      | succ i =>
        cases rows with
        | nil => simp
        | cons a tail =>
          constructor
          · intro mem
            obtain ⟨_,_,same⟩ := List.mem_map.mp mem
            exact ⟨by simp,same⟩
          · rintro ⟨_,rfl⟩
            exact List.mem_map.mpr ⟨a,by simp,rfl⟩
    have eq := (atTarget m hm).trans (atTarget n hn).symm
    by_cases a : (true,x) ∈ bytes.take m
    · simp only [copy,ite_eq_left a,ite_eq_left (eq.mp a)]
    · have b : (true,x) ∉ bytes.take n := fun h => a (eq.mpr h)
      simp only [copy,ite_eq_right a,ite_eq_right b]
  · intro lt le
    rw [List.length_take,List.length_take,size]
    omega

end IsaWitness.Chip.GB10
end
