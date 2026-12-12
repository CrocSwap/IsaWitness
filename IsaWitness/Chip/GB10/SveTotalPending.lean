/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveChainPendingBound
public import IsaWitness.Chip.GB10.SveFullTraceRetires
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors

public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate

set_option maxRecDepth 16000

open Leak
set_option maxHeartbeats 1000000
theorem gb10_sve_total_pending {real : Type} [SailReal real]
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
        final.regs.PSTATE.EL ≠ EL0)
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    let rows := fun pair : State × State => dataVATraceV3 (eventDelta pair.1 pair.2)
    let counts := attempts.map fun pair => (rows pair).length
    (∀ n ∈ counts, 0 < n) → counts.Pairwise (· < ·) →
    ∀ project : Option Nat → BitVec 64,
    let cuts := fun pair : State × State =>
      let xs := (rows pair).map fun r => (r.2.2,project r.1,r.2.1)
      (List.range' 1 ((rows pair).length - 1)).map fun k => xs.take k
    let allObs := (attempts.map cuts).flatten ++ cuts (s,final)
    allObs.length ≤ 120 ∧ (allObs.length = 120 →
      (attempts.map cuts).flatten.length = 105 ∧ (cuts (s,final)).length = 15 ∧
      final.regs.PSTATE.EL = EL0 ∧ final.regs._PC = s.regs._PC + 4#64) := by
  intro rows counts positive increasing project cuts allObs
  have prior : (attempts.map cuts).flatten.length ≤ 105 :=
    (gb10_sve_chain_pending_bound (real := real) attempts selected positive increasing project).2.2.2
  have last : (cuts (s,final)).length = (dataVATraceV3 (eventDelta s final)).length - 1 := by
    unfold cuts
    rw [List.length_map,List.length_range']
  have lim := (gb10_sve_byte_events H matched host wb aligned view p hp hit ok).1
  unfold allObs
  rw [List.length_append]
  refine ⟨by omega,?_⟩
  intro tight
  have full : (dataVATraceV3 (eventDelta s final)).length = 16 := by omega
  obtain ⟨user,_,pc,_⟩ := (gb10_sve_full_trace_retires H matched host wb aligned view p hp hit ok).2 full
  exact ⟨by omega,by omega,user,pc⟩

end IsaWitness.Chip.GB10
end
