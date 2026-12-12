/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveNextFault
public import IsaWitness.Chip.GB10.SveTraceDistance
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
theorem gb10_sve_fault_range {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    final.regs.PSTATE.EL ≠ EL0 →
    ∀ first rest, dataVATraceV3 (eventDelta s final) = first :: rest →
    let addr := fun row : Option Nat × Nat × Bool => BitVec.ofNat 64 (row.1.getD 0)
    ∃ va : BitVec 64,
      (va - addr first).toNat ≤ 15 ∧
      (∀ row ∈ first :: rest, (addr row - addr first).toNat < (va - addr first).toNat) ∧
      ∃ (drawn : __InstrEnc × BitVec 32) (sF sX z u : State) (ex : exception) (d : AccessDescriptor),
        ReachExec s sF sX drawn w ∧
        (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .error (.User ex) z ∧
        (Mem_read va 1 d u = .error (.User (.Error_ExceptionTaken ())) z ∨
         ∃ byte : BitVec 8, Mem_set va 1 d byte u = .error (.User (.Error_ExceptionTaken ())) z) := by
  intro above first rest eq
  have pos : 0 < (dataVATraceV3 (eventDelta s final)).length := by rw [eq,List.length_cons]; omega
  obtain ⟨va,_,near,call⟩ := gb10_sve_next_fault H matched host wb aligned view p hp hit ok above pos
  rw [eq] at near
  have bound := (near first (List.mem_cons_self ..)).2
  refine ⟨va,bound,?_,call⟩
  intro row hr
  have step := near row hr
  have forward (a b : BitVec 64)
      (last : 0 < (va - b).toNat ∧ (va - b).toNat ≤ 15)
      (low : (b - a).toNat ≤ 15) : (b - a).toNat < (va - a).toNat := by
    have chain : (va - b) + (b - a) = va - a := by
      rw [BitVec.sub_eq_add_neg b a,← BitVec.add_assoc,BitVec.sub_add_cancel,BitVec.sub_eq_add_neg]
    rw [← chain,BitVec.toNat_add,Nat.mod_eq_of_lt (by omega)]
    omega
  refine forward _ _ step ?_
  rcases List.mem_cons.mp hr with rfl | h
  · rw [BitVec.sub_self]; decide
  have ord := gb10_sve_trace_distance H matched host wb aligned view p hp hit ok
  rw [eq] at ord
  exact ((List.pairwise_cons.mp ord).1 row h).2

end IsaWitness.Chip.GB10
end
