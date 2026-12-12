/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveStoreNextVA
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
private theorem nested_suffix {α : Type} (xs : List α) (p q : α → Bool)
    (incl : ∀ a, p a = true → q a = true)
    (sorted : xs.Pairwise (fun a b => p a = true → p b = true)) :
    (xs.filter p) <:+ (xs.filter q) := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons a xs ih =>
    obtain ⟨tail,order⟩ := List.pairwise_cons.mp sorted
    cases h : p a with
    | true =>
      have allP : xs.filter p = xs := List.filter_eq_self.mpr fun b mem => tail b mem h
      have allQ : xs.filter q = xs := List.filter_eq_self.mpr fun b mem => incl b (tail b mem h)
      refine ⟨[],?_⟩
      simp only [List.nil_append,List.filter_cons_of_pos h,List.filter_cons_of_pos (incl a h),allP,allQ]
    | false =>
      obtain ⟨pre,eq⟩ := ih order
      cases g : q a with
      | false => exact ⟨pre,by simpa [h,g] using eq⟩
      | true => exact ⟨a :: pre,by simp [h,g,eq]⟩

theorem gb10_sve_fault_line_suffix {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    final.regs.PSTATE.EL ≠ EL0 → 0 < (dataVATraceV3 (eventDelta s final)).length →
    (p.key = st1bBrKey ∨ p.key = st1bBiKey) →
    let rows := dataVATraceV3 (eventDelta s final)
    let addr := fun r : Option Nat × Nat × Bool => BitVec.ofNat 64 (r.1.getD 0)
    ∃ (va : BitVec 64) (u z : State) (d : AccessDescriptor) (byte : BitVec 8),
      Mem_set va 1 d byte u = .error (.User (.Error_ExceptionTaken ())) z ∧
      (rows.filter fun r => decide ((addr r).toNat / 64 = va.toNat / 64)) <:+
      (rows.filter fun r => decide ((addr r).toNat / 4096 = va.toNat / 4096)) := by
  intro above pos store rows addr
  obtain ⟨va,u,z,d,byte,call,_,near⟩ :=
    gb10_sve_store_next_va H matched host wb aligned view p hp hit ok above pos store
  refine ⟨va,u,z,d,byte,call,nested_suffix _ _ _ ?_ ?_⟩
  · intro a
    simp only [decide_eq_true_eq]
    omega
  have order : rows.Pairwise (fun a b =>
      0 < (addr b - addr a).toNat ∧ (addr b - addr a).toNat ≤ 15) :=
    gb10_sve_trace_distance H matched host wb aligned view p hp hit ok
  refine order.imp_of_mem ?_
  intro a b ha hb cross
  have left : (va - addr a).toNat ≤ 15 := (near a ha).2
  have right : (va - addr b).toNat ≤ 15 := (near b hb).2
  have x := (addr a).isLt
  have y := (addr b).isLt
  have zlim := va.isLt
  simp only [BitVec.toNat_sub,decide_eq_true_eq] at left right cross ⊢
  omega

end IsaWitness.Chip.GB10
end
