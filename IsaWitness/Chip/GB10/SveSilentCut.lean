/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveNoReadAfterWrite
public import IsaWitness.Chip.GB10.SveByteCut
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate

set_option maxRecDepth 16000

open Leak
open scoped List
theorem gb10_sve_silent_cut {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    ∀ project : Option Nat → BitVec 64,
    let accesses := (dataVATraceV3 (eventDelta s final)).map fun row =>
      (row.2.2,project row.1,row.2.1)
    let bytes := accesses.flatMap fun a =>
      (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
    ∀ k : Nat, (∀ va, (true,va) ∉ bytes.take k) →
    ∀ (α : Type) (mem new : BitVec 64 → α),
    let commit := fun n va => if (true,va) ∈ bytes.take n then new va else mem va
    commit k = mem ∧ (0 < k → ∀ n, commit n = mem) := by
  intro project accesses bytes k silent α mem new commit
  have idle (n : Nat) (noneWritten : ∀ va, (true,va) ∉ bytes.take n) : commit n = mem := by
    funext va
    apply ite_eq_right
    exact noneWritten va
  refine ⟨idle k silent,?_⟩
  intro positive n
  apply idle
  intro va seen
  have uniform := (gb10_sve_no_read_after_write H matched host wb aligned view p hp hit ok).1
  have flat : bytes = (dataVATraceV3 (eventDelta s final)).map (fun r => (r.2.2,project r.1)) :=
    (gb10_sve_byte_cut H matched host wb aligned view p hp hit ok project
      (fun xs m => xs.take m) (fun m => by simp) (fun _ _ _ => rfl)
      (fun _ _ _ _ => rfl) k).2.1
  have inBytes : (true,va) ∈ bytes := List.mem_of_mem_take seen
  rw [flat] at inBytes silent
  obtain ⟨row,hr,e⟩ := List.mem_map.mp inBytes
  have w : row.2.2 = true := (Prod.mk.inj e).1
  cases eq : dataVATraceV3 (eventDelta s final) with
  | nil => rw [eq] at hr; contradiction
  | cons first rest =>
    rw [eq] at silent uniform hr
    have start := (uniform first List.mem_cons_self row hr).trans w
    cases k with
    | zero => contradiction
    | succ m =>
      apply silent (project first.1)
      rw [List.map_cons,List.take_succ_cons,start]
      exact List.mem_cons_self

end IsaWitness.Chip.GB10
end
