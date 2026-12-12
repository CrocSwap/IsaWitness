/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveNoReadAfterWrite
public import IsaWitness.Chip.GB10.SveByteCut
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

theorem gb10_sve_cut_domain {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (project : Option Nat → BitVec 64)
    (cut : List (Bool × BitVec 64 × Nat) → Nat → List (Bool × BitVec 64 × Nat))
    (nil : ∀ n, cut [] n = [])
    (zero : ∀ wr va tail, cut ((wr,va,1) :: tail) 0 = [])
    (step : ∀ wr va tail n, cut ((wr,va,1) :: tail) (n+1) = (wr,va,1) :: cut tail n)
    (n : Nat) :
    let rows := dataVATraceV3 (eventDelta s final)
    let xs := rows.map fun row => (row.2.2,project row.1,row.2.1)
    let flat := fun ys : List (Bool × BitVec 64 × Nat) =>
      ys.flatMap fun a => (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
    let complete := flat xs
    let seen := flat (cut xs n)
    let allowed := List.range' 1 (complete.length - 1)
    (n ∈ allowed ↔ 0 < n ∧ n < complete.length) ∧
    (n ∈ allowed ↔ seen ≠ [] ∧ seen <+: complete ∧ seen ≠ complete) ∧
    (∀ va, (false,va) ∈ complete → (true,va) ∉ complete) ∧
    (∀ va, (false,va) ∈ seen → (true,va) ∉ complete) := by
  intro rows xs flat complete seen allowed
  have safe : ∀ va, (false,va) ∈ complete → (true,va) ∉ complete :=
    gb10_sve_no_read_of_written H matched host wb aligned view p hp hit ok project
  have eq : seen = complete.take n :=
    (gb10_sve_byte_cut H matched host wb aligned view p hp hit ok project cut nil zero step n).2.2
  have pre : seen <+: complete := eq.symm ▸ List.take_prefix n complete
  have domain : n ∈ allowed ↔ 0 < n ∧ n < complete.length := by
    unfold allowed
    rw [List.mem_range'_1]
    omega
  refine ⟨domain,?_,safe,fun va hr => safe va (pre.subset hr)⟩
  rw [domain]
  constructor
  · intro h
    have size : seen.length = n := by rw [eq,List.length_take,Nat.min_eq_left (Nat.le_of_lt h.2)]
    refine ⟨?_,pre,?_⟩
    · intro e; rw [e,List.length_nil] at size; omega
    · intro e; rw [e] at size; omega
  · rintro ⟨nonempty,_,short⟩
    constructor
    · exact Nat.pos_of_ne_zero (fun h => nonempty (by rw [eq,h,List.take_zero]))
    · exact Nat.lt_of_not_ge (fun h => short (eq.trans (List.take_of_length_le h)))

end IsaWitness.Chip.GB10
end
