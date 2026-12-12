/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveNextFault
public import IsaWitness.Chip.GB10.SveTraceDistance
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Leak IsaWitness.Std.Exception.SvcDecode
set_option autoImplicit false
set_option maxRecDepth 15000
open Forms.Sve
theorem gb10_sve_page_offset_safe {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    final.regs.PSTATE.EL ≠ EL0 →
    0 < (dataVATraceV3 (eventDelta s final)).length →
    let addresses := (dataVATraceV3 (eventDelta s final)).map fun row =>
      BitVec.ofNat 64 (row.1.getD 0)
    let off := fun a : BitVec 64 => a.toNat % 4096
    ∃ va : BitVec 64,
      ((addresses ++ [va]).map off).Nodup ∧
      (∀ a ∈ addresses ++ [va], ∀ b ∈ addresses ++ [va], off a = off b → a = b) ∧
      ∃ (drawn : __InstrEnc × BitVec 32) (sF sX z u : State) (ex : exception) (d : AccessDescriptor),
        ReachExec s sF sX drawn w ∧
        (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .error (.User ex) z ∧
        (Mem_read va 1 d u = .error (.User (.Error_ExceptionTaken ())) z ∨
         ∃ byte : BitVec 8, Mem_set va 1 d byte u = .error (.User (.Error_ExceptionTaken ())) z) := by
  intro above pos addresses off
  obtain ⟨va,_,near,call⟩ := gb10_sve_next_fault H matched host wb aligned view p hp hit ok above pos
  let R := fun a b : BitVec 64 => 0 < (b-a).toNat ∧ (b-a).toNat ≤ 15
  have ordered : (addresses ++ [va]).Pairwise R := by
    apply List.pairwise_append.mpr
    refine ⟨List.pairwise_map.mpr (gb10_sve_trace_distance H matched host wb aligned view p hp hit ok),
      by simp,?_⟩
    intro a ha b hb
    obtain ⟨row,h,rfl⟩ := List.mem_map.mp ha
    obtain rfl := List.mem_singleton.mp hb
    exact near row h
  have distinct : ((addresses ++ [va]).map off).Nodup := by
    apply List.pairwise_map.mpr
    refine ordered.imp ?_
    intro a b h eq
    change a.toNat % 4096 = b.toNat % 4096 at eq
    have sum := congrArg BitVec.toNat (BitVec.sub_add_cancel b a)
    rw [BitVec.toNat_add] at sum
    unfold R at h
    omega
  refine ⟨va,distinct,?_,call⟩
  generalize addresses ++ [va] = xs at distinct ⊢
  clear ordered
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.nodup_cons] at distinct
    intro a ha b hb eq
    rcases List.mem_cons.mp ha with rfl | ma <;> rcases List.mem_cons.mp hb with h | mb
    · exact h.symm
    · exact (distinct.1 (List.mem_map.mpr ⟨b,mb,eq.symm⟩)).elim
    · subst b
      exact (distinct.1 (List.mem_map.mpr ⟨a,ma,eq⟩)).elim
    · exact ih distinct.2 a ma b mb eq
end IsaWitness.Chip.GB10
end
