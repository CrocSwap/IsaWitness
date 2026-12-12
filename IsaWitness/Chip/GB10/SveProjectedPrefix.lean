/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveNoReadAfterWrite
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
theorem gb10_sve_projected_prefix {real : Type} [SailReal real]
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
    ∀ pre, pre <+: bytes →
      (∀ va, (false,va) ∈ pre → (true,va) ∉ pre) ∧
      (∀ va, (true,va) ∈ pre → (false,va) ∉ bytes) ∧
      (∀ va, (false,va) ∈ pre → (true,va) ∉ bytes) := by
  intro project accesses bytes pre cut
  have dis : ∀ va, (false,va) ∈ bytes → (true,va) ∉ bytes :=
    gb10_sve_no_read_of_written H matched host wb aligned view p hp hit ok project
  exact ⟨fun va r t => dis va (cut.subset r) (cut.subset t),
    fun va t r => dis va r (cut.subset t), fun va r => dis va (cut.subset r)⟩

end IsaWitness.Chip.GB10
end
