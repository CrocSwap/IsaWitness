/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveFaultCandidates
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Leak IsaWitness.Std.Exception.SvcDecode
set_option autoImplicit false
set_option maxRecDepth 16000

theorem sve_candidates_unique (start : BitVec 64) (k : Nat) :
    let candidates := (List.range' k (16 - k)).map (fun i => start + BitVec.ofNat 64 i)
    candidates.Nodup ∧
    candidates.Pairwise (fun a b => (a - start).toNat < (b - start).toNat) ∧
    candidates.map (fun va => (va - start).toNat) = List.range' k (16 - k) := by
  intro candidates
  have recover : candidates.map (fun va => (va - start).toNat) = List.range' k (16 - k) := by
    unfold candidates
    rw [List.map_map]
    conv => rhs; rw [← List.map_id (List.range' k (16 - k))]
    apply List.map_congr_left
    intro i hi
    obtain ⟨lo,lt⟩ := List.mem_range'_1.mp hi
    change (start + BitVec.ofNat 64 i - start).toNat = i
    rw [BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have ordered : candidates.Pairwise (fun a b => (a - start).toNat < (b - start).toNat) := by
    have sorted : (candidates.map (fun va => (va - start).toNat)).Pairwise (· < ·) := by
      rw [recover]
      exact List.pairwise_lt_range' 1
    exact List.pairwise_map.mp sorted
  exact ⟨ordered.imp (fun h eq => by subst_vars; exact Nat.lt_irrefl _ h),ordered,recover⟩

theorem gb10_sve_candidates_unique {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    final.regs.PSTATE.EL ≠ EL0 →
    ∀ first rest, dataVATraceV3 (eventDelta s final) = first :: rest →
      let start := BitVec.ofNat 64 (first.1.getD 0)
      let k := (first :: rest).length
      let candidates := (List.range' k (16 - k)).map (fun i => start + BitVec.ofNat 64 i)
      candidates.Nodup ∧
      candidates.Pairwise (fun a b => (a - start).toNat < (b - start).toNat) ∧
      candidates.length = 16 - k ∧
      ∃ va ∈ candidates,
      ∃ (drawn : __InstrEnc × BitVec 32) (sF sX z u : State) (ex : exception) (d : AccessDescriptor),
        ReachExec s sF sX drawn w ∧
        (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .error (.User ex) z ∧
        (Mem_read va 1 d u = .error (.User (.Error_ExceptionTaken ())) z ∨
         ∃ byte : BitVec 8, Mem_set va 1 d byte u = .error (.User (.Error_ExceptionTaken ())) z) := by
  intro above first rest eq start k candidates
  have ordered := sve_candidates_unique start k
  exact ⟨ordered.1,ordered.2.1,
    gb10_sve_fault_candidates H matched host wb aligned view p hp hit ok above first rest eq⟩

end IsaWitness.Chip.GB10
end
