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
theorem gb10_sve_load_cut_replay {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    (p.key = ld1bBrKey ∨ p.key = ld1bBiKey) →
    ∀ (lookup : BitVec 64 → Nat) (schedule : List ((Option Nat → BitVec 64) × Nat)),
    let before := fun va => s.mem.get? (lookup va)
    let after := fun va => final.mem.get? (lookup va)
    let commit := fun (mem : BitVec 64 → Option (BitVec 8))
        (step : (Option Nat → BitVec 64) × Nat) =>
      let accesses := (dataVATraceV3 (eventDelta s final)).map fun row =>
        (row.2.2,step.1 row.1,row.2.1)
      let bytes := accesses.flatMap fun a =>
        (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
      fun va => if (true,va) ∈ bytes.take step.2 then after va else mem va
    schedule.foldl commit before = before := by
  intro load lookup schedule before after commit
  have idle (mem : BitVec 64 → Option (BitVec 8)) (step : (Option Nat → BitVec 64) × Nat) :
      commit mem step = mem :=
    gb10_sve_read_prefix_mem H matched host wb aligned view p hp hit ok load step.1 step.2 _ mem after
  induction schedule with
  | nil => rfl
  | cons a tail ih => rw [List.foldl_cons,idle,ih]

end IsaWitness.Chip.GB10
end
