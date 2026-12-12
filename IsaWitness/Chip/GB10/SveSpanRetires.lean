/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveFaultRange
public import IsaWitness.Chip.GB10.SveWordRetires
public import IsaWitness.Chip.GB10.SvePatternNext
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
theorem gb10_sve_span_retires {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    ∀ first rest, dataVATraceV3 (eventDelta s final) = first :: rest →
      ∀ row ∈ first :: rest,
      (BitVec.ofNat 64 (row.1.getD 0) - BitVec.ofNat 64 (first.1.getD 0)).toNat = 15 →
      final.regs.PSTATE.EL = EL0 ∧ cycleA64Word s = some w ∧
      final.regs._PC = s.regs._PC + 4#64 ∧
      ∃ drawn sF sX t u, ReachExec s sF sX drawn w ∧
        (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .ok () t ∧
        PMUEvent PMU_EVENT_INST_RETIRED t = .ok () u ∧ userEnd u = .ok () final := by
  intro first rest eq row h dist
  have user : final.regs.PSTATE.EL = EL0 := by
    apply Classical.byContradiction
    intro above
    obtain ⟨va,limit,prior,_⟩ := gb10_sve_fault_range H matched host wb aligned view p hp hit ok above first rest eq
    have impossible (a b : Nat) (e : a = 15) (lt : a < b) (le : b ≤ 15) : False := by omega
    exact impossible _ _ dist (prior row h) limit
  obtain ⟨obs,drawn,f,x,reach,_,t,u,retire⟩ := gb10_sve_word_retires H matched aligned view p hp hit ok user
  exact ⟨user,obs,gb10_sve_pattern_next H matched aligned view p hp hit ok user,drawn,f,x,t,u,reach,retire⟩

end IsaWitness.Chip.GB10
end
