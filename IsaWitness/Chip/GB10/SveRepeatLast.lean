/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Chip.GB10.SveRepeatTraffic
public import IsaWitness.Chip.GB10.SveFullTraceRetires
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
theorem gb10_sve_repeat_last {real : Type} [SailReal real]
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
    ∀ r : Nat, (∀ n, 0 < n → counts.count n ≤ r) →
      counts.sum = 120 * r → counts.count 15 = r := by
  intro rows counts r cap total
  have upper : ∀ n ∈ counts, n < 16 := by
    intro n mem
    obtain ⟨pair,h,rfl⟩ := List.mem_map.mp mem
    obtain ⟨w,c,acc,p,H,matched,host,wb,aligned,view,hp,hit,ok,above⟩ := selected pair h
    exact (gb10_sve_full_trace_retires H matched host wb aligned view p hp hit ok).1 above
  let smaller := counts.filter (fun i => i != 15)
  have lt : ∀ i ∈ smaller, i < 15 := by
    intro i hi
    obtain ⟨mem,diff⟩ := List.mem_filter.mp hi
    have ne : i ≠ 15 := by simpa using diff
    have h := upper i mem
    omega
  have bound := budget smaller r 15 lt
    (fun i pos => Nat.le_trans (List.Sublist.count_le i List.filter_sublist) (cap i pos))
  rw [show (List.range 15).sum = 105 by decide] at bound
  have sum : counts.sum = smaller.sum + 15 * counts.count 15 := split_sum counts 15
  have maxCount := cap 15 (by decide)
  omega

end IsaWitness.Chip.GB10
end
