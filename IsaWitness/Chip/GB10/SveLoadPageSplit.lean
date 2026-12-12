/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveLoadDistOrder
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
private theorem split_at {α : Type} (dist : α → Nat) (k : Nat) (xs : List α)
    (dec : xs.Pairwise (fun a b => dist b < dist a)) :
    ∃ pre post, xs = pre ++ post ∧ (∀ x ∈ pre, k < dist x) ∧ (∀ x ∈ post, dist x ≤ k) := by
  induction xs with
  | nil => exact ⟨[],[],by simp⟩
  | cons x xs ih =>
    obtain ⟨less,tail⟩ := List.pairwise_cons.mp dec
    by_cases before : k < dist x
    · obtain ⟨l,r,eq,h,g⟩ := ih tail
      refine ⟨x :: l,r,by rw [eq]; rfl,?_,g⟩
      intro y mem
      rcases List.mem_cons.mp mem with rfl | m
      · exact before
      · exact h y m
    · refine ⟨[],x :: xs,rfl,by simp,?_⟩
      intro y mem
      rcases List.mem_cons.mp mem with rfl | m
      · omega
      · have := less y m
        omega

private theorem classify (a f : BitVec 64) (near : (f - a).toNat ≤ 15) :
    (f.toNat % 4096 < (f - a).toNat →
      a.toNat / 4096 = (f.toNat / 4096 + (2^52 - 1)) % 2^52) ∧
    ((f - a).toNat ≤ f.toNat % 4096 → a.toNat / 4096 = f.toNat / 4096) := by
  have ha := a.isLt
  have hf := f.isLt
  rw [BitVec.toNat_sub] at near ⊢
  omega

theorem gb10_sve_load_page_split {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    final.regs.PSTATE.EL ≠ EL0 → 0 < (dataVATraceV3 (eventDelta s final)).length →
    (p.key = ld1bBrKey ∨ p.key = ld1bBiKey) →
    let rows := dataVATraceV3 (eventDelta s final)
    let addr := fun r : Option Nat × Nat × Bool => BitVec.ofNat 64 (r.1.getD 0)
    ∃ (va : BitVec 64) (u z : State) (d : AccessDescriptor),
      Mem_read va 1 d u = .error (.User (.Error_ExceptionTaken ())) z ∧
      ∃ pre post, rows = pre ++ post ∧
        (∀ r ∈ pre, (addr r).toNat / 4096 = (va.toNat / 4096 + (2^52 - 1)) % 2^52) ∧
        (∀ r ∈ post, (addr r).toNat / 4096 = va.toNat / 4096) := by
  intro above pos isLoad rows addr
  obtain ⟨va,u,z,d,call,near,order⟩ :=
    gb10_sve_load_dist_order H matched host wb aligned view p hp hit ok above pos isLoad
  obtain ⟨pre,post,eq,l,r⟩ :=
    split_at (fun a => (va - addr a).toNat) (va.toNat % 4096) rows order
  refine ⟨va,u,z,d,call,pre,post,eq,?_,?_⟩
  · intro a h
    have mem : a ∈ rows := by rw [eq]; exact List.mem_append_left _ h
    exact (classify (addr a) va (near a mem).2).1 (l a h)
  · intro a h
    have mem : a ∈ rows := by rw [eq]; exact List.mem_append_right _ h
    exact (classify (addr a) va (near a mem).2).2 (r a h)

end IsaWitness.Chip.GB10
end
