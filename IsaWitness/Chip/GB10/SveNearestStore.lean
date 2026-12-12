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
theorem gb10_sve_nearest_store {real : Type} [SailReal real]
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
    ∃ (va : BitVec 64) (u z : State) (d : AccessDescriptor) (byte : BitVec 8), ∃ pre last,
      Mem_set va 1 d byte u = .error (.User (.Error_ExceptionTaken ())) z ∧
      rows = pre ++ [last] ∧
      (∀ r ∈ rows, 0 < (va - addr r).toNat ∧ (va - addr r).toNat ≤ 15) ∧
      ∀ r ∈ pre, (va - addr last).toNat < (va - addr r).toNat := by
  intro above pos store rows addr
  obtain ⟨va,u,z,d,byte,call,_,near⟩ :=
    gb10_sve_store_next_va H matched host wb aligned view p hp hit ok above pos store
  have nonempty : rows ≠ [] := List.ne_nil_of_length_pos pos
  have split {α : Type} (xs : List α) (hne : xs ≠ []) : ∃ ys y, xs = ys ++ [y] := by
    induction xs with
    | nil => exact False.elim (hne rfl)
    | cons x xs ih =>
      by_cases h : xs = []
      · subst xs
        exact ⟨[],x,rfl⟩
      obtain ⟨ys,y,eq⟩ := ih h
      exact ⟨x :: ys,y,congrArg (List.cons x) eq⟩
  obtain ⟨pre,last,decomp⟩ := split rows nonempty
  refine ⟨va,u,z,d,byte,pre,last,call,decomp,near,?_⟩
  have order : rows.Pairwise (fun a b =>
      0 < (addr b - addr a).toNat ∧ (addr b - addr a).toNat ≤ 15) :=
    gb10_sve_trace_distance H matched host wb aligned view p hp hit ok
  rw [decomp] at order
  intro r hr
  have cross := (List.pairwise_append.mp order).2.2 r hr last List.mem_cons_self
  have earlier : (va - addr r).toNat ≤ 15 :=
    (near r (show r ∈ rows by rw [decomp]; exact List.mem_append_left _ hr)).2
  have later : (va - addr last).toNat ≤ 15 :=
    (near last (show last ∈ rows by rw [decomp]; exact List.mem_append_right _ List.mem_cons_self)).2
  have a := (addr r).isLt
  have b := (addr last).isLt
  have c := va.isLt
  simp only [BitVec.toNat_sub] at earlier later cross ⊢
  omega

end IsaWitness.Chip.GB10
end
