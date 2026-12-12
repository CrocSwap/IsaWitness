/- SPDX-License-Identifier: Apache-2.0 -/
module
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

theorem gb10_sve_obs_prefix_order {real : Type} [SailReal real]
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
    (m n : Nat) :
    let rows := dataVATraceV3 (eventDelta s final)
    let xs := rows.map fun row => (row.2.2,project row.1,row.2.1)
    let flat := fun ys : List (Bool × BitVec 64 × Nat) =>
      ys.flatMap fun a => (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
    m ≤ rows.length → n ≤ rows.length →
      (cut xs m <+: cut xs n ↔ m ≤ n) ∧
      (flat (cut xs m) <+: flat (cut xs n) ↔ m ≤ n) := by
  intro rows xs flat hm hn
  have order {α : Type} (ys : List α) (len : ys.length = rows.length) :
      ys.take m <+: ys.take n ↔ m ≤ n := by
    constructor
    · intro h
      have le := h.length_le
      rw [List.length_take,List.length_take,len,Nat.min_eq_left hm,Nat.min_eq_left hn] at le
      exact le
    intro le
    have pre := List.take_prefix m (ys.take n)
    rwa [List.take_take,Nat.min_eq_left le] at pre
  have cuts := gb10_sve_byte_cut H matched host wb aligned view p hp hit ok project cut nil zero step
  have eq (i : Nat) : cut xs i = xs.take i ∧ flat (cut xs i) = (flat xs).take i :=
    ⟨(cuts i).1,(cuts i).2.2⟩
  have total : flat xs = rows.map (fun row => (row.2.2,project row.1)) := (cuts m).2.1
  rw [(eq m).2,(eq n).2,(eq m).1,(eq n).1]
  exact ⟨order xs (by unfold xs; rw [List.length_map]),order (flat xs) (by rw [total,List.length_map])⟩

end IsaWitness.Chip.GB10
end
