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
private theorem filter_suffix {α : Type} (p : α → Bool) (xs : List α)
    (order : xs.Pairwise (fun a b => p a = true → p b = true)) :
    xs.filter p <:+ xs := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨forward,tail⟩ := List.pairwise_cons.mp order
    by_cases h : p x = true
    · have all : (x :: xs).filter p = x :: xs := by
        apply List.filter_eq_self.mpr
        intro y mem
        rcases List.mem_cons.mp mem with rfl | hy
        · exact h
        · exact forward y hy h
      rw [all]
      exact ⟨[],rfl⟩
    · obtain ⟨pre,eq⟩ := ih tail
      refine ⟨x :: pre,?_⟩
      simp [h,eq]

private theorem same_page (a b f : BitVec 64) (ab : (b - a).toNat ≤ 15)
    (bf : (f - b).toNat ≤ 15) (af : a.toNat / 4096 = f.toNat / 4096) :
    b.toNat / 4096 = f.toNat / 4096 := by
  have ha := a.isLt
  have hb := b.isLt
  have hf := f.isLt
  rw [BitVec.toNat_sub] at ab bf
  omega

theorem gb10_sve_fault_page_suffix {real : Type} [SailReal real]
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
      some va.toNat ∉ rows.map Prod.fst ∧
      rows.filter (fun r => decide ((addr r).toNat / 4096 = va.toNat / 4096)) <:+ rows := by
  intro above pos store rows addr
  obtain ⟨va,u,z,d,byte,call,absent,near⟩ :=
    gb10_sve_store_next_va H matched host wb aligned view p hp hit ok above pos store
  refine ⟨va,u,z,d,byte,call,absent,?_⟩
  apply filter_suffix
  have order : rows.Pairwise (fun a b =>
      0 < (addr b - addr a).toNat ∧ (addr b - addr a).toNat ≤ 15) :=
    gb10_sve_trace_distance H matched host wb aligned view p hp hit ok
  apply order.imp_of_mem
  intro a b _ hb dist first
  exact decide_eq_true (same_page (addr a) (addr b) va dist.2 (near b hb).2
    (of_decide_eq_true first))

end IsaWitness.Chip.GB10
end
