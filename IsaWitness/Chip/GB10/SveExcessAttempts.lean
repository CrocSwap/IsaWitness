/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveRepeatWitness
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
theorem gb10_sve_excess_attempts {real : Type} [SailReal real]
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
    ∀ (last : State × State) (z r : Nat), z + 15 * r + 1 < (attempts ++ [last]).length →
      (z + 1 ≤ counts.count 0 ∧ ∃ pair ∈ attempts, rows pair = []) ∨
      ∃ n, 0 < n ∧ n ≤ 15 ∧ r + 1 ≤ counts.count n ∧
        ∃ pair ∈ attempts, (rows pair).length = n := by
  intro rows counts last z r many
  by_cases zero : counts.count 0 ≤ z
  · right
    apply gb10_sve_repeat_witness (real := real) attempts selected r
    have cap (n : Nat) (_ : 0 < n) (_ : n ≤ 15) : counts.count n ≤ counts.length :=
      List.count_le_length
    have len : attempts.length = counts.count 0 + (counts.filter (fun n => n != 0)).length :=
      (gb10_sve_repeat_limit (real := real) attempts selected counts.length cap).2
    rw [List.length_append,List.length_singleton] at many
    change 15 * r < (counts.filter (fun n => n != 0)).length
    omega
  · left
    have mem : 0 ∈ counts := List.count_pos_iff.mp (by omega)
    obtain ⟨pair,h,empty⟩ := List.mem_map.mp mem
    exact ⟨by omega,pair,h,List.eq_nil_of_length_eq_zero empty⟩

end IsaWitness.Chip.GB10
end
