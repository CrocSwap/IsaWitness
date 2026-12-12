/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveFullTraceRetires
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Cycle.OutcomeDefs
public import IsaWitness.Chip.GB10.SveRepeatLimit
public import IsaWitness.Chip.GB10.SveFlatUnique
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Leak IsaWitness.Std.Exception.SvcDecode
set_option autoImplicit false
set_option maxRecDepth 16000
theorem gb10_sve_repeat_copies {real : Type} [SailReal real]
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
    ∀ r : Nat, (∀ n : Nat, 0 < n → n ≤ 15 → counts.count n ≤ r) →
      let bytes := fun pair : State × State =>
        ((rows pair).map fun row => (row.2.2,BitVec.ofNat 64 (row.1.getD 0),row.2.1)).flatMap
          fun a => (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
      ∀ va : BitVec 64, ((attempts.flatMap bytes).map Prod.snd).count va ≤ 15 * r := by
  intro rows counts r cap bytes va
  have agg (xs : List (State × State)) (sub : xs ⊆ attempts) :
      ((xs.flatMap bytes).map Prod.snd).count va ≤
        ((xs.map fun pair => (rows pair).length).filter fun n => n != 0).length := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      have rest := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
      obtain ⟨w,c,acc,p,H,matched,host,wb,aligned,view,hp,hit,ok,_⟩ :=
        selected a (sub List.mem_cons_self)
      have single : ((bytes a).map Prod.snd).count va ≤ 1 :=
        List.nodup_iff_count.mp (gb10_sve_flat_unique H matched host wb aligned view p hp hit ok).1 va
      rw [List.flatMap_cons,List.map_append,List.count_append,List.map_cons,List.filter_cons]
      by_cases h : (rows a).length = 0
      · have bare : bytes a = [] := by simp [bytes,List.length_eq_zero_iff.mp h]
        simpa [h,bare] using rest
      · simp only [bne_iff_ne,ne_eq,h,not_false_eq_true,ite_true,List.length_cons]
        omega
  exact Nat.le_trans (agg attempts (fun _ h => h))
    (gb10_sve_repeat_limit attempts selected r cap).1

end IsaWitness.Chip.GB10
end
