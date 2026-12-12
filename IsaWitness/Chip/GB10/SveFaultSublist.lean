/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveOrderedSublist
public import IsaWitness.Chip.GB10.SveFaultRange
public import IsaWitness.Chip.GB10.SveFullStart
public import IsaWitness.Chip.GB10.SveTraceSpan
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Leak IsaWitness.Std.Exception.SvcDecode
set_option autoImplicit false
set_option maxRecDepth 16000
open scoped List
theorem gb10_sve_fault_sublist {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    {w₂ : BitVec 32} {s₂ final₂ : State} {c₂ : Translate.Cfg} {acc₂ : AccessDescriptor}
    (H₂ : SveFetchHyp s₂ c₂ acc₂) (matched₂ : MatchesChipFull gb10 s₂.regs)
    (host₂ : Translate.runVal (TranslationRegime EL0) s₂ = some .Regime_EL20) (wb₂ : WBMap s₂)
    (aligned₂ : s₂.regs._PC.toNat % 4 = 0) (view₂ : fetchWord? s₂ s₂.regs._PC = some w₂)
    (p₂ : Pattern model) (hp₂ : p₂ ∈ patterns)
    (hit₂ : w₂ &&& p₂.descriptor.mask = p₂.descriptor.value)
    (ok₂ : (__TopLevel (real := real) () : SailM Unit) s₂ = .ok () final₂) :
    final.regs.PSTATE.EL ≠ EL0 →
    ∀ first rest, dataVATraceV3 (eventDelta s final) = first :: rest →
    (dataVATraceV3 (eventDelta s₂ final₂)).length = 16 →
    (dataVATraceV3 (eventDelta s₂ final₂)).head? = some first →
    let addr := fun row : Option Nat × Nat × Bool => BitVec.ofNat 64 (row.1.getD 0)
    ∃ va : BitVec 64, (va - addr first).toNat ≤ 15 ∧
      (first :: rest) <+ (dataVATraceV3 (eventDelta s₂ final₂)).take (va - addr first).toNat ∧
      ∃ (drawn : __InstrEnc × BitVec 32) (sF sX z u : State) (ex : exception) (d : AccessDescriptor),
        ReachExec s sF sX drawn w ∧
        (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .error (.User ex) z ∧
        (Mem_read va 1 d u = .error (.User (.Error_ExceptionTaken ())) z ∨
         ∃ byte : BitVec 8, Mem_set va 1 d byte u = .error (.User (.Error_ExceptionTaken ())) z) := by
  intro above first rest eq full same addr
  obtain ⟨va,limit,prior,call⟩ :=
    gb10_sve_fault_range H matched host wb aligned view p hp hit ok above first rest eq
  refine ⟨va,limit,?_,call⟩
  obtain ⟨start,wr,head,rows,_⟩ :=
    gb10_sve_full_start H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ full
  have firstEq : first = (some start.toNat,1,wr) := Option.some.inj (same.symm.trans head)
  have base : addr first = start := by
    rw [firstEq]
    exact BitVec.eq_of_toNat_eq (by simp [addr])
  let dis := fun row => (addr row - addr first).toNat
  obtain ⟨positive,sorted⟩ := gb10_sve_relative_order H matched host wb aligned view p hp hit ok first rest eq
  have order : ((first :: rest).map dis).Pairwise (· < ·) := by
    rw [List.map_cons,List.pairwise_cons]
    refine ⟨?_,sorted⟩
    intro n hn
    obtain ⟨row,hr,rfl⟩ := List.mem_map.mp hn
    have zero : dis first = 0 := by unfold dis; rw [BitVec.sub_self]; rfl
    rw [zero]
    exact (positive row hr).1
  have sub : ((first :: rest).map dis) <+ List.range' 0 (va - addr first).toNat := by
    apply sve_ordered_sublist order
    intro i hi
    obtain ⟨row,hr,rfl⟩ := List.mem_map.mp hi
    rw [Nat.zero_add]
    exact ⟨Nat.zero_le _,prior row hr⟩
  let entry := fun i : Nat => (some (start + BitVec.ofInt 64 i).toNat,1,wr)
  obtain ⟨origin,dir,span⟩ := gb10_sve_trace_span H matched host wb aligned view p hp hit ok
  rw [eq] at span
  have hdir := span.subset List.mem_cons_self
  rw [firstEq] at hdir
  obtain ⟨_,_,word⟩ := List.mem_map.mp hdir
  have sameDir : dir = wr := congrArg (fun r => r.2.2) word
  subst dir
  have back : ((first :: rest).map dis).map entry = first :: rest := by
    rw [List.map_map]
    conv => rhs; rw [← List.map_id (first :: rest)]
    apply List.map_congr_left
    intro row hr
    have diff : BitVec.ofInt 64 (dis row) = addr row - addr first := by
      apply BitVec.eq_of_toNat_eq
      unfold dis
      rw [BitVec.toNat_ofInt,Int.emod_eq_of_lt (by omega)
        (by exact_mod_cast (addr row - addr first).isLt)]
      rfl
    change (some (start + BitVec.ofInt 64 (dis row)).toNat,1,wr) = row
    rw [diff,base,BitVec.add_comm,BitVec.sub_add_cancel]
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp (span.subset hr)
    simp [addr]
  rw [rows,← List.map_take,sve_take_offsets (Nat.le_trans limit (by decide))]
  exact back ▸ sub.map entry

end IsaWitness.Chip.GB10
end
