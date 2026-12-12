/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveFaultCount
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
theorem gb10_sve_fault_count_gap {real : Type} [SailReal real]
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
      ∃ va : BitVec 64, (first :: rest).length ≤ (va - addr first).toNat ∧
        (va - addr first).toNat ≤ 15 ∧
        (∀ row ∈ first :: rest, (addr row - addr first).toNat < (va - addr first).toNat) ∧
        (∀ k : Nat, k < (va - addr first).toNat →
          k ∉ (first :: rest).map (fun row => (addr row - addr first).toNat) →
          (first :: rest).length < (va - addr first).toNat) ∧
      ∃ (drawn : __InstrEnc × BitVec 32) (sF sX z u : State) (ex : exception) (d : AccessDescriptor),
        ReachExec s sF sX drawn w ∧
        (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .error (.User ex) z ∧
        (Mem_read va 1 d u = .error (.User (.Error_ExceptionTaken ())) z ∨
         ∃ byte : BitVec 8, Mem_set va 1 d byte u = .error (.User (.Error_ExceptionTaken ())) z) := by
  intro above first rest eq addr
  obtain ⟨va,bound,limit,prior,call⟩ := gb10_sve_fault_count H matched host wb aligned view p hp hit ok above first rest eq
  refine ⟨va,bound,limit,prior,?_,call⟩
  let delta := fun row => (addr row - addr first).toNat
  obtain ⟨positive,inc⟩ := gb10_sve_relative_order H matched host wb aligned view p hp hit ok first rest eq
  have order : ((first :: rest).map delta).Pairwise (· < ·) := by
    rw [List.map_cons,List.pairwise_cons]
    refine ⟨?_,inc⟩
    intro i hi
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hi
    have zero : delta first = 0 := by unfold delta; rw [BitVec.sub_self]; rfl
    rw [zero]
    exact (positive r hr).1
  have subset : (first :: rest).map delta ⊆ List.range (va - addr first).toNat := by
    intro i hi
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hi
    exact List.mem_range.mpr (prior r hr)
  intro k lt gap
  have unique : (k :: (first :: rest).map delta).Nodup :=
    List.nodup_cons.mpr ⟨gap,order.imp fun h => Nat.ne_of_lt h⟩
  have ext : k :: (first :: rest).map delta ⊆ List.range (va - addr first).toNat := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl | old
    · exact List.mem_range.mpr lt
    · exact subset old
  have size := unique.length_le_of_subset ext
  rw [List.length_cons,List.length_map,List.length_range] at size
  exact size

end IsaWitness.Chip.GB10
end
