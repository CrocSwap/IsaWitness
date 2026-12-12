/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveReadPrefixMem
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
theorem gb10_sve_load_changed_bound {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    (p.key = ld1bBrKey ∨ p.key = ld1bBiKey) →
    ∀ project : Option Nat → BitVec 64,
    let accesses := (dataVATraceV3 (eventDelta s final)).map fun row =>
      (row.2.2,project row.1,row.2.1)
    let bytes := accesses.flatMap fun a =>
      (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
    ∀ (α : Type) (before newMem : BitVec 64 → α) (k : Nat) (changed : List (BitVec 64)),
    let commit := fun va => if (true,va) ∈ bytes.take k then newMem va else before va
    (∀ va ∈ changed, commit va ≠ before va) →
    changed = [] ∧ changed.length = 0 ∧
      (final.regs.PSTATE.EL ≠ EL0 → k < bytes.length → changed.length ≠ 14) := by
  intro load project accesses bytes α before newMem k changed commit diff
  have same : commit = before :=
    gb10_sve_read_prefix_mem H matched host wb aligned view p hp hit ok load project k α before newMem
  cases changed with
  | nil => exact ⟨rfl, rfl, fun _ _ => by decide⟩
  | cons va rest => exact False.elim (diff va (List.mem_cons_self ..) (congrFun same va))

end IsaWitness.Chip.GB10
end
