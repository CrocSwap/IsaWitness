/- SPDX-License-Identifier: Apache-2.0 -/
module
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
theorem gb10_sve_pending_count {real : Type} [SailReal real]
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
    :
    let rows := dataVATraceV3 (eventDelta s final)
    let xs := rows.map fun row => (row.2.2,project row.1,row.2.1)
    let counts := List.range' 1 (rows.length - 1)
    let obs := counts.map (cut xs)
    obs.Nodup ∧ obs.length = rows.length - 1 ∧ obs.length ≤ 15 ∧
      ∀ ys, ys ∈ obs ↔ ∃ k, 0 < k ∧ k < rows.length ∧ cut xs k = ys := by
  intro rows xs counts obs
  have legal (k) : k ∈ counts ↔ 0 < k ∧ k < rows.length := by
    unfold counts
    rw [List.mem_range']
    constructor
    · rintro ⟨i,lt,rfl⟩
      omega
    · rintro ⟨pos,lt⟩
      exact ⟨k-1,by omega,by omega⟩
  have lengths : obs.map List.length = counts := by
    unfold obs
    rw [List.map_map]
    conv => rhs; rw [← List.map_id counts]
    apply List.map_congr_left
    intro k hk
    have eq : cut xs k = xs.take k :=
      (gb10_sve_byte_cut H matched host wb aligned view p hp hit ok project cut nil zero step k).1
    change (cut xs k).length = k
    rw [eq,List.length_take]
    exact Nat.min_eq_left (by unfold xs; rw [List.length_map]; exact Nat.le_of_lt ((legal k).mp hk).2)
  have size : obs.length = rows.length - 1 := by simp [obs,counts]
  have lim : rows.length ≤ 16 := (gb10_sve_byte_events H matched host wb aligned view p hp hit ok).1
  refine ⟨?_,size,by omega,?_⟩
  · have h : (obs.map List.length).Nodup := by rw [lengths]; exact List.nodup_range'
    exact (List.pairwise_map.mp h).imp fun ne eq => ne (congrArg List.length eq)
  intro ys
  unfold obs
  simp only [List.mem_map,legal,and_assoc]

end IsaWitness.Chip.GB10
end
