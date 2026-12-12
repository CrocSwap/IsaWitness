/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveRepeatLimit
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
theorem gb10_sve_attempt_limit {real : Type} [SailReal real]
    (attempts : List (State × State))
    (selected : ∀ pair ∈ attempts,
      let s := pair.1
      let final := pair.2
      ∃ (w : BitVec 32) (c : Translate.Cfg) (acc : AccessDescriptor) (p : Pattern model),
        SveFetchHyp s c acc ∧ MatchesChipFull gb10 s.regs ∧
        Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20 ∧ WBMap s ∧
        s.regs._PC.toNat % 4 = 0 ∧ fetchWord? s s.regs._PC = some w ∧ p ∈ patterns ∧
        w &&& p.descriptor.mask = p.descriptor.value ∧
        (__TopLevel (real := real) () : SailM Unit) s = .ok () final ∧
        final.regs.PSTATE.EL ≠ EL0) :
    let rows := fun pair : State × State => dataVATraceV3 (eventDelta pair.1 pair.2)
    let counts := attempts.map fun pair => (rows pair).length
    ∀ z r : Nat, counts.count 0 ≤ z →
      (∀ n : Nat, 0 < n → n ≤ 15 → counts.count n ≤ r) →
      ∀ last : State × State,
      (attempts ++ [last]).length ≤ z + 15 * r + 1 ∧
      ((attempts ++ [last]).length = z + 15 * r + 1 →
        counts.count 0 = z ∧ (counts.filter (fun n => n != 0)).length = 15 * r) := by
  intro rows counts z r zeros cap last
  have limit : (counts.filter (fun n => n != 0)).length ≤ 15 * r ∧
      attempts.length = counts.count 0 + (counts.filter (fun n => n != 0)).length :=
    gb10_sve_repeat_limit (real := real) attempts selected r cap
  rw [List.length_append,List.length_singleton]
  omega

end IsaWitness.Chip.GB10
end
