/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveByteEvents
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

private theorem unit_cut
    (cut : List (Bool × BitVec 64 × Nat) → Nat → List (Bool × BitVec 64 × Nat))
    (nil : ∀ n, cut [] n = [])
    (zero : ∀ wr va tail, cut ((wr,va,1) :: tail) 0 = [])
    (step : ∀ wr va tail n, cut ((wr,va,1) :: tail) (n+1) = (wr,va,1) :: cut tail n)
    (xs : List (Bool × BitVec 64 × Nat)) (unit : ∀ a ∈ xs, a.2.2 = 1) (n : Nat) :
    cut xs n = xs.take n := by
  induction xs generalizing n with
  | nil => simpa using nil n
  | cons a xs ih =>
    obtain ⟨wr,va,len⟩ := a
    have h : len = 1 := unit _ List.mem_cons_self
    subst len
    cases n with
    | zero => exact zero wr va xs
    | succ k =>
      rw [step,List.take_succ_cons,ih (fun b hb => unit b (List.mem_cons_of_mem _ hb))]

private theorem unit_flat (xs : List (Bool × BitVec 64 × Nat)) (unit : ∀ a ∈ xs, a.2.2 = 1) :
    (xs.flatMap fun a => (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)) =
      xs.map (fun a => (a.1,a.2.1)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.flatMap_cons,unit a List.mem_cons_self,ih (fun b hb => unit b (List.mem_cons_of_mem _ hb))]
    simp [show List.range 1 = [0] by rfl]

theorem gb10_sve_byte_cut {real : Type} [SailReal real]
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
    cut xs n = xs.take n ∧
    flat xs = rows.map (fun row => (row.2.2,project row.1)) ∧
    flat (cut xs n) = (flat xs).take n := by
  intro rows xs flat
  have unit (a) (ha : a ∈ xs) : a.2.2 = 1 := by
    obtain ⟨row,mem,rfl⟩ := List.mem_map.mp ha
    obtain ⟨_,_,rfl,_⟩ := (gb10_sve_byte_events H matched host wb aligned view p hp hit ok).2 row mem
    rfl
  have eq := unit_cut cut nil zero step xs unit n
  refine ⟨eq,?_,?_⟩
  · rw [show flat xs = _ from unit_flat xs unit]
    unfold xs
    rw [List.map_map]
    rfl
  · unfold flat
    rw [eq,unit_flat xs unit,unit_flat (xs.take n) (fun a h => unit a (List.mem_of_mem_take h)),List.map_take]

end IsaWitness.Chip.GB10
end
