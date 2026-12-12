/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveCycleUnique
public import IsaWitness.Chip.GB10.SveNextFault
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
theorem gb10_sve_attempt_unique {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (above : final.regs.PSTATE.EL ≠ EL0)
    (pos : 0 < (dataVATraceV3 (eventDelta s final)).length) :
    let rows := dataVATraceV3 (eventDelta s final)
    ∃ va : BitVec 64, some va.toNat ∉ rows.map Prod.fst ∧
      (∀ wr : Bool, ((rows ++ [(some va.toNat,1,wr)]).map Prod.fst).Nodup) ∧
      ∃ drawn sF sX z u ex d, ReachExec s sF sX drawn w ∧
        (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .error (.User ex) z ∧
        (Mem_read va 1 d u = .error (.User (.Error_ExceptionTaken ())) z ∨
          ∃ byte, Mem_set va 1 d byte u = .error (.User (.Error_ExceptionTaken ())) z) := by
  obtain ⟨va,fresh,_,failed⟩ := gb10_sve_next_fault H matched host wb aligned view p hp hit ok above pos
  have unique := (gb10_sve_cycle_unique H matched host wb aligned view p hp hit ok).2.1
  refine ⟨va,fresh,?_,failed⟩
  intro wr
  rw [List.map_append,List.map_cons,List.map_nil]
  apply List.pairwise_append.mpr
  refine ⟨unique,by simp,?_⟩
  intro a ha b hb
  rw [List.mem_singleton] at hb
  subst b
  intro eq
  subst a
  exact fresh ha

end IsaWitness.Chip.GB10
end
