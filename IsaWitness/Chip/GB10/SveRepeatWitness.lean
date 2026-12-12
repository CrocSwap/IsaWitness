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
theorem gb10_sve_repeat_witness {real : Type} [SailReal real]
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
    ∀ r : Nat, 15 * r < (counts.filter (fun n => n != 0)).length →
      ∃ n, 0 < n ∧ n ≤ 15 ∧ r + 1 ≤ counts.count n ∧
        ∃ pair ∈ attempts, (rows pair).length = n := by
  intro rows counts r many
  apply Classical.byContradiction
  intro absent
  have cap (n : Nat) (pos : 0 < n) (small : n ≤ 15) : counts.count n ≤ r := by
    apply Nat.le_of_not_lt
    intro extra
    have mem : n ∈ counts := List.count_pos_iff.mp (by omega)
    exact absent ⟨n,pos,small,extra,List.mem_map.mp mem⟩
  exact Nat.not_lt_of_ge
    (gb10_sve_repeat_limit (real := real) attempts selected r cap).1 many

end IsaWitness.Chip.GB10
end
