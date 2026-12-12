/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveZeroTraffic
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

theorem gb10_sve_zero_observation {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (empty : dataVATraceV3 (eventDelta s final) = [])
    (seen bound : Nat) (project : Option Nat → BitVec 64) :
    let rows := dataVATraceV3 (eventDelta s final)
    let obs := rows.map fun row => (row.2.2,project row.1,row.2.1)
    let flat := fun ys : List (Bool × BitVec 64 × Nat) =>
      ys.flatMap fun a => (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
    ∃ n, bound < n ∧ seen < n ∧
      (List.replicate n obs).take seen = List.replicate seen [] ∧
      (List.replicate n obs).flatten = (List.replicate seen obs).flatten ∧
      ((List.replicate n obs).map flat).flatten.length = 0 ∧
      ∀ pair ∈ List.replicate n (s,final),
        (__TopLevel (real := real) () : SailM Unit) pair.1 = .ok () pair.2 ∧
        dataVATraceV3 (eventDelta pair.1 pair.2) = [] := by
  intro rows obs flat
  let n := bound + seen + 1
  have bare (r : Nat) := gb10_sve_zero_traffic H matched host wb aligned view p hp hit ok project
    (fun xs k => xs.take k) (fun k => by simp) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
    obs.length r (.inr empty)
  have noTraffic (r : Nat) : (List.replicate r obs).flatten = [] ∧
      ((List.replicate r obs).map flat).flatten = [] := by
    have h := bare r
    have h₁ : (List.replicate r (obs.take obs.length)).flatten = [] := h.2.1
    have h₂ : ((List.replicate r (obs.take obs.length)).map flat).flatten = [] := h.2.2.1
    simpa only [List.take_length] using And.intro h₁ h₂
  refine ⟨n,by omega,by omega,?_,(noTraffic n).1.trans (noTraffic seen).1.symm,?_,?_⟩
  · rw [List.take_replicate,Nat.min_eq_left (by omega)]
    simp [obs,rows,empty]
  · rw [(noTraffic n).2]; rfl
  · intro pair mem
    have eq := (List.mem_replicate.mp mem).2
    subst pair
    exact ⟨ok,empty⟩
end IsaWitness.Chip.GB10
end
