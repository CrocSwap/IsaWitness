/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SvePendingCount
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
theorem gb10_sve_projection_count {real : Type} [SailReal real]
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
    :
    let rows := dataVATraceV3 (eventDelta s final)
    let obs := fun f : Option Nat → BitVec 64 =>
      let xs := rows.map fun row => (row.2.2,f row.1,row.2.1)
      (List.range' 1 (rows.length - 1)).map (cut xs)
    (obs project).Nodup ∧ (obs project₂).Nodup ∧
      (obs project).length = (obs project₂).length ∧
      (obs project).length = rows.length - 1 ∧
      (obs project).map List.length = (obs project₂).map List.length := by
  intro rows obs
  obtain ⟨nd,len,_⟩ := gb10_sve_pending_count H matched host wb aligned view p hp hit ok
    project cut nil zero step
  obtain ⟨nd₂,len₂,_⟩ := gb10_sve_pending_count H matched host wb aligned view p hp hit ok
    project₂ cut nil zero step
  refine ⟨nd,nd₂,len.trans len₂.symm,len,?_⟩
  unfold obs
  rw [List.map_map,List.map_map]
  apply List.map_congr_left
  intro n _
  have lengths (f : Option Nat → BitVec 64) :
      (cut (rows.map fun row => (row.2.2,f row.1,row.2.1)) n).length = min n rows.length := by
    have eq := (gb10_sve_byte_cut H matched host wb aligned view p hp hit ok
      f cut nil zero step n).1
    unfold rows
    rw [eq,List.length_take,List.length_map]
  exact (lengths project).trans (lengths project₂).symm

end IsaWitness.Chip.GB10
end
