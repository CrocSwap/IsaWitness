/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveTraceDistance
public import IsaWitness.Chip.GB10.SveFaultChainBound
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
theorem gb10_sve_retry_multiplicity {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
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
    (∀ n ∈ counts, 0 < n) → counts.Pairwise (· < ·) →
    (∀ pair ∈ attempts, rows pair <+: rows (s,final)) →
    let addresses := fun pair => (rows pair).map fun r => BitVec.ofNat 64 (r.1.getD 0)
    let last := addresses (s,final)
    let traffic := attempts.flatMap addresses ++ last
    ∀ va, traffic.count va ≤ 16 ∧ (va ∈ traffic ↔ va ∈ last) := by
  intro rows counts positive increasing prefixes addresses last traffic va
  have bound := (gb10_sve_fault_chain_bound attempts selected positive increasing).1
  have unique : last.Nodup := by
    apply List.pairwise_map.mpr
    have dist := gb10_sve_trace_distance H matched host wb aligned view p hp hit ok
    refine dist.imp ?_
    intro a b h eq
    change BitVec.ofNat 64 (a.1.getD 0) = BitVec.ofNat 64 (b.1.getD 0) at eq
    have lt := h.1
    rw [eq,BitVec.sub_self] at lt
    contradiction
  have sub : ∀ pair ∈ attempts, (addresses pair).Sublist last :=
    fun pair h => (prefixes pair h).sublist.map _
  have cost (ps : List (State × State)) (incl : ps ⊆ attempts) :
      (ps.flatMap addresses).count va ≤ ps.length := by
    induction ps with
    | nil => simp
    | cons pair rest ih =>
      have one := List.nodup_iff_count.mp ((sub pair (incl (List.mem_cons_self ..))).nodup unique) va
      have more := ih (fun _ h => incl (List.mem_cons_of_mem _ h))
      rw [List.flatMap_cons,List.count_append,List.length_cons]
      omega
  unfold traffic
  constructor
  · rw [List.count_append]
    have one := List.nodup_iff_count.mp unique va
    have earlier := cost attempts (fun _ h => h)
    omega
  · rw [List.mem_append]
    refine ⟨?_,Or.inr⟩
    rintro (h | h)
    · obtain ⟨pair,hp,mem⟩ := List.mem_flatMap.mp h
      exact (sub pair hp).subset mem
    · exact h

end IsaWitness.Chip.GB10
end
