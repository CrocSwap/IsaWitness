/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveByteCut
public import IsaWitness.Chip.GB10.SveNoReadAfterWrite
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

theorem gb10_sve_pending_gap {real : Type} [SailReal real]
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
    let observed := flat (cut xs n)
    let complete := flat xs
    0 < n → n < complete.length →
      cut xs n <+: xs ∧ observed <+: complete ∧ observed.length = n ∧
      observed.length < complete.length ∧
      complete = observed ++ complete.drop n ∧
      (complete.drop n).length = complete.length - n ∧
      1 ≤ complete.length - observed.length ∧ complete.length - observed.length ≤ 15 ∧
      n ≤ 15 ∧ ∀ va, (false,va) ∈ observed → (true,va) ∉ complete := by
  intro rows xs flat observed complete positive strict
  obtain ⟨prefixRows,whole,pre⟩ :=
    gb10_sve_byte_cut H matched host wb aligned view p hp hit ok project cut nil zero step n
  change observed = complete.take n at pre
  have size : observed.length = n := by
    rw [pre,List.length_take,Nat.min_eq_left (Nat.le_of_lt strict)]
  have total : complete.length ≤ 16 := by
    change complete = rows.map (fun row => (row.2.2,project row.1)) at whole
    rw [whole,List.length_map]
    exact (gb10_sve_byte_events H matched host wb aligned view p hp hit ok).1
  refine ⟨?_,?_,size,by omega,?_,List.length_drop,by omega,by omega,by omega,?_⟩
  · unfold xs rows
    rw [prefixRows]
    exact List.take_prefix _ _
  · rw [pre]
    exact List.take_prefix _ _
  · rw [pre,List.take_append_drop]
  intro va read
  rw [pre] at read
  exact gb10_sve_no_read_of_written H matched host wb aligned view p hp hit ok project va
    (List.mem_of_mem_take read)

end IsaWitness.Chip.GB10
end
