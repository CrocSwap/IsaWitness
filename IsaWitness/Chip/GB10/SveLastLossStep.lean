/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveCommitStep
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
theorem gb10_sve_last_loss_step {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (write : p.key = st1bBrKey ∨ p.key = st1bBiKey) :
    ∀ project : Option Nat → BitVec 64,
    let rows := dataVATraceV3 (eventDelta s final)
    let accesses := rows.map fun row => (row.2.2,project row.1,row.2.1)
    let bytes := accesses.flatMap fun a =>
      (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
    ∀ (left right payload : BitVec 64 → BitVec 8) (k : Nat), bytes.length = k+1 →
      let after := fun (mem : BitVec 64 → BitVec 8) (n : Nat) (a : BitVec 64) =>
        if (true,a) ∈ bytes.take n then payload a else mem a
      ∃ va : Nat, (rows.drop k).head? = some (some va,1,true) ∧
        some va ∉ (rows.take k).map Prod.fst ∧
        ∀ a, (after left bytes.length a ≠ after right bytes.length a ↔
          after left k a ≠ after right k a ∧ a ≠ project (some va)) ∧
          ((after left k a ≠ after right k a ∧ after left bytes.length a = after right bytes.length a) ↔
            after left k a ≠ after right k a ∧ a = project (some va)) := by
  intro project rows accesses bytes left right payload k size after
  have strict : k < bytes.length := by omega
  obtain ⟨va,headVA,fresh,step,_⟩ :=
    gb10_sve_commit_step H matched host wb aligned view p hp hit ok write project left payload k strict
  change bytes.take (k+1) = bytes.take k ++ [(true,project (some va))] at step
  refine ⟨va,headVA,fresh,?_⟩
  intro a
  have update (mem) : after mem bytes.length a =
      if a = project (some va) then payload a else after mem k a := by
    unfold after
    rw [size,step]
    by_cases eq : a = project (some va) <;> simp [eq]
  rw [update left,update right]
  by_cases eq : a = project (some va) <;> simp [eq]

end IsaWitness.Chip.GB10
end
