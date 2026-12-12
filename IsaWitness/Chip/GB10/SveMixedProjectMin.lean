/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveMixedProjectPrefix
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
theorem gb10_sve_mixed_project_min {real : Type} [SailReal real]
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
    final.regs.PSTATE.EL ≠ EL0 → final₂.regs.PSTATE.EL ≠ EL0 →
    (p.key = ld1bBrKey ∨ p.key = ld1bBiKey) →
    (p₂.key = st1bBrKey ∨ p₂.key = st1bBiKey) →
    let xs := dataVATraceV3 (eventDelta s final)
    let ys := dataVATraceV3 (eventDelta s₂ final₂)
    let addr := fun r : Option Nat × Nat × Bool => BitVec.ofNat 64 (r.1.getD 0)
    0 < xs.length → 0 < ys.length →
    ∃ (va vb : BitVec 64) (u z v t : State) (d e : AccessDescriptor) (byte : BitVec 8),
      Mem_read va 1 d u = .error (.User (.Error_ExceptionTaken ())) z ∧
      Mem_set vb 1 e byte v = .error (.User (.Error_ExceptionTaken ())) t ∧
      (
        ∀ (α : Type) (old payload : BitVec 64 → α) (m n : Nat),
          let project := fun (n : Nat) (payload : BitVec 64 → α) (x : BitVec 64) =>
            if x ∈ xs.map addr ++ [va] ∧ x ∈ (ys.take n).map addr then payload x else old x
          let accesses := ys.map fun q => (q.2.2,addr q,q.2.1)
          let bytes := accesses.flatMap fun a =>
            (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
          let copy := fun (k : Nat) (new : BitVec 64 → α) (x : BitVec 64) => if (true,x) ∈ bytes.take k then new x else old x
          let obs := fun mem : BitVec 64 → α => (xs.map addr ++ [va]).map fun x => (x,mem x)
          project n (project m payload) = project (min m n) payload ∧
          ∀ k ≤ min m n, obs (copy k (project n (project m payload))) = obs (copy k payload)) := by
  intro above above₂ isLoad isStore xs ys addr px py
  obtain ⟨va,vb,u,z,v,t,d,e,byte,ld,st,law⟩ :=
    gb10_sve_mixed_project_prefix H matched host wb aligned view p hp hit ok
      H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above above₂ isLoad isStore px py
  refine ⟨va,vb,u,z,v,t,d,e,byte,ld,st,?_⟩
  intro α old payload m n project accesses bytes copy obs
  have eq : project n (project m payload) = project (min m n) payload := by
    funext x
    have sub {i j : Nat} (h : i ≤ j) (hx : x ∈ (ys.take i).map addr) :
        x ∈ (ys.take j).map addr := by
      obtain ⟨r,hr,e⟩ := List.mem_map.mp hx
      exact List.mem_map.mpr ⟨r,(List.take_prefix_take_left h).subset hr,e⟩
    unfold project
    by_cases h : x ∈ xs.map addr ++ [va] ∧ x ∈ (ys.take (min m n)).map addr
    · rw [ite_eq_left ⟨h.1,sub (Nat.min_le_right _ _) h.2⟩,
        ite_eq_left ⟨h.1,sub (Nat.min_le_left _ _) h.2⟩,ite_eq_left h]
    · rw [ite_eq_right h]
      split
      · next hn =>
        split
        · next hm =>
          exact False.elim (h ⟨hn.1,by
            rcases Nat.le_total m n with le | le
            · rw [Nat.min_eq_left le] <;> exact hm.2
            · rw [Nat.min_eq_right le] <;> exact hn.2⟩)
        · rfl
      · rfl
  refine ⟨eq,?_⟩
  rw [eq]
  exact law α old payload (min m n)

end IsaWitness.Chip.GB10
end
