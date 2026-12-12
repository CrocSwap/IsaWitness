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

theorem gb10_sve_obs_lengths {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (project project₂ : Option Nat → BitVec 64)
    (cut : List (Bool × BitVec 64 × Nat) → Nat → List (Bool × BitVec 64 × Nat))
    (nil : ∀ n, cut [] n = [])
    (zero : ∀ wr va tail, cut ((wr,va,1) :: tail) 0 = [])
    (step : ∀ wr va tail n, cut ((wr,va,1) :: tail) (n+1) = (wr,va,1) :: cut tail n)
    (m n : Nat) :
    let rows := dataVATraceV3 (eventDelta s final)
    let xs := rows.map fun row => (row.2.2,project row.1,row.2.1)
    let ys := rows.map fun row => (row.2.2,project₂ row.1,row.2.1)
    let flat := fun zs : List (Bool × BitVec 64 × Nat) =>
      zs.flatMap fun a => (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
    m < (flat xs).length → n < (flat ys).length →
      (cut xs m).length = m ∧ (cut ys n).length = n ∧
      ((cut xs m).length = (cut ys n).length ↔ m = n) ∧
      ((flat (cut xs m)).length < (flat (cut ys n)).length ↔ m < n) := by
  intro rows xs ys flat hm hn
  have lens (f : Option Nat → BitVec 64) (k : Nat) :
      let zs := rows.map fun row => (row.2.2,f row.1,row.2.1)
      k < (flat zs).length → (cut zs k).length = k ∧ (flat (cut zs k)).length = k := by
    intro zs strict
    obtain ⟨eq,allBytes,part⟩ := gb10_sve_byte_cut H matched host wb aligned view p hp hit ok f cut nil zero step k
    have size : (flat zs).length = zs.length := by
      change flat zs = rows.map (fun row => (row.2.2,f row.1)) at allBytes
      rw [allBytes,List.length_map]
      exact (List.length_map _).symm
    change cut zs k = zs.take k at eq
    change flat (cut zs k) = (flat zs).take k at part
    constructor
    · rw [eq,List.length_take]; omega
    · rw [part,List.length_take]; omega
  obtain ⟨a,b⟩ := lens project m hm
  obtain ⟨c,d⟩ := lens project₂ n hn
  exact ⟨a,c,by rw [a,c],by rw [b,d]⟩

end IsaWitness.Chip.GB10
end
