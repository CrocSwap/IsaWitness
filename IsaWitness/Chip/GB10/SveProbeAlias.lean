/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveAliasCollision
public import IsaWitness.Chip.GB10.SveStoreNoRead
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
theorem gb10_sve_probe_alias {real : Type} [SailReal real]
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
    ¬ (rows.map fun r => project r.1).Nodup →
    ∃ k, 0 < k ∧ k < bytes.length ∧ bytes.take k ≠ bytes.take (k+1) ∧
      (bytes.take k).length = k ∧ (bytes.take (k+1)).length = k+1 ∧
      ∀ before other : BitVec 64 → BitVec 8,
        let probe := fun (mem : BitVec 64 → BitVec 8) (n : Nat) (value : BitVec 8) a =>
          if (true,a) ∈ bytes.take n then value else mem a
        let difference := fun mem n a => probe mem n 0 a ≠ probe mem n 1 a
        difference before k = difference other (k+1) ∧
          probe before k 0 = probe before (k+1) 0 ∧
          probe before k 1 = probe before (k+1) 1 := by
  intro project rows accesses bytes collision
  obtain ⟨k,pos,lt,distinct,same⟩ :=
    gb10_sve_alias_collision H matched host wb aligned view p hp hit ok write project collision
  refine ⟨k,pos,lt,distinct,?_,?_,?_⟩
  · rw [List.length_take,Nat.min_eq_left (Nat.le_of_lt lt)]
  · rw [List.length_take,Nat.min_eq_left lt]
  intro before other probe difference
  have low : probe before k 0 = probe before (k+1) 0 := same before (fun _ => 0)
  have high : probe before k 1 = probe before (k+1) 1 := same before (fun _ => 1)
  refine ⟨?_,low,high⟩
  funext a
  unfold difference
  rw [low,high]
  by_cases hitByte : (true,a) ∈ bytes.take (k+1) <;> simp [probe,hitByte]

end IsaWitness.Chip.GB10
end
