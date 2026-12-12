/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveFaultCountGap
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
theorem gb10_sve_fault_tight {real : Type} [SailReal real]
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
        ((va - addr first).toNat = (first :: rest).length →
          (first :: rest).map addr = (List.range (first :: rest).length).map
            (fun i => addr first + BitVec.ofNat 64 i)) ∧
      ∃ (drawn : __InstrEnc × BitVec 32) (sF sX z u : State) (ex : exception) (d : AccessDescriptor),
        ReachExec s sF sX drawn w ∧
        (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .error (.User ex) z ∧
        (Mem_read va 1 d u = .error (.User (.Error_ExceptionTaken ())) z ∨
         ∃ byte : BitVec 8, Mem_set va 1 d byte u = .error (.User (.Error_ExceptionTaken ())) z) := by
  intro above first rest eq addr
  obtain ⟨va,bound,limit,prior,gap,call⟩ := gb10_sve_fault_count_gap H matched host wb aligned view p hp hit ok above first rest eq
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
  intro tight
  have exactIndices : (first :: rest).map delta = List.range (va - addr first).toNat := by
    apply List.Perm.eq_of_pairwise (fun a b _ _ ab ba => by omega) order List.pairwise_lt_range
    apply (List.perm_ext_iff_of_nodup (order.imp fun lt => Nat.ne_of_lt lt) List.nodup_range).mpr
    intro k
    refine ⟨fun mem => subset mem,fun mem => ?_⟩
    apply Classical.byContradiction
    intro absent
    have lt := gap k (List.mem_range.mp mem) absent
    exact (Nat.ne_of_lt lt) tight.symm
  rw [tight] at exactIndices
  rw [← exactIndices,List.map_map]
  apply List.map_congr_left
  intro r _
  change addr r = addr first + BitVec.ofNat 64 (addr r - addr first).toNat
  rw [BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.add_comm,BitVec.sub_add_cancel]

end IsaWitness.Chip.GB10
end
