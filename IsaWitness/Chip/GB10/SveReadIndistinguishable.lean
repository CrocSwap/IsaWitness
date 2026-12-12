/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SvePendingCount
public import IsaWitness.Chip.GB10.SveReadPrefixMem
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
theorem gb10_sve_read_indistinguishable {real : Type} [SailReal real]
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
    (load : p.key = ld1bBrKey ∨ p.key = ld1bBiKey) :
    let rows := dataVATraceV3 (eventDelta s final)
    let xs := rows.map fun row => (row.2.2,project row.1,row.2.1)
    let obs := (List.range' 1 (rows.length - 1)).map (cut xs)
    let bytes := xs.flatMap fun a =>
      (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
    obs.Nodup ∧ obs.length = rows.length - 1 ∧
    ∀ (α : Type) (mem new : BitVec 64 → α) (i j : Nat),
      let copy := fun n (va : BitVec 64) =>
        if (true,va) ∈ bytes.take n then new va else mem va
      copy i = copy j ∧ copy i = mem ∧
      (i < j → j ≤ rows.length → cut xs i ≠ cut xs j) := by
  intro rows xs obs bytes
  obtain ⟨nd,len,_⟩ := gb10_sve_pending_count H matched host wb aligned view p hp hit ok
    project cut nil zero step
  refine ⟨nd,len,?_⟩
  intro α mem new i j copy
  have same (n) : copy n = mem :=
    gb10_sve_read_prefix_mem H matched host wb aligned view p hp hit ok load project n α mem new
  refine ⟨(same i).trans (same j).symm,same i,?_⟩
  intro lt le eq
  have size (n) : (cut xs n).length = min n rows.length := by
    have e : cut xs n = xs.take n :=
      (gb10_sve_byte_cut H matched host wb aligned view p hp hit ok project cut nil zero step n).1
    rw [e,List.length_take]
    simp [xs]
  have h := congrArg List.length eq
  rw [size,size] at h
  omega

end IsaWitness.Chip.GB10
end
