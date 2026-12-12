/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveStallWitness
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
theorem gb10_sve_stall_traffic {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (failed : final.regs.PSTATE.EL ≠ EL0) :
    let rows := fun pair : State × State => dataVATraceV3 (eventDelta pair.1 pair.2)
    0 < (rows (s,final)).length →
    ∀ bound : Nat, ∃ attempts : List (State × State),
      attempts.length = bound + 1 ∧
      (∀ pair ∈ attempts,
        (__TopLevel (real := real) () : SailM Unit) pair.1 = .ok () pair.2 ∧
        pair.2.regs.PSTATE.EL ≠ EL0 ∧ rows pair = rows (s,final)) ∧
      (attempts.flatMap rows).length = (bound + 1) * (rows (s,final)).length ∧
      bound < (attempts.flatMap rows).length := by
  intro rows positive bound
  obtain ⟨attempts,len,same,_⟩ :=
    gb10_sve_stall_witness H matched host wb aligned view p hp hit ok failed
      (fun opt => BitVec.ofNat 64 (opt.getD 0)) (fun _ => 0) (fun _ => 0)
      (rows (s,final)).length (bound+1)
  have traffic (xs : List (State × State)) (sub : xs ⊆ attempts) :
      (xs.flatMap rows).length = xs.length * (rows (s,final)).length := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have eq : rows x = rows (s,final) := (same x (sub (List.mem_cons_self ..))).2.2
      rw [List.flatMap_cons,List.length_append,eq,ih (fun _ h => sub (List.mem_cons_of_mem _ h)),
        List.length_cons,Nat.succ_mul,Nat.add_comm]
  have exactLen := traffic attempts (fun _ h => h)
  rw [len] at exactLen
  refine ⟨attempts,len,same,exactLen,?_⟩
  rw [exactLen]
  exact Nat.le_mul_of_pos_right _ positive

end IsaWitness.Chip.GB10
end
