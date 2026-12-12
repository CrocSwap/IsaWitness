/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveMixedRetryWindow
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
private theorem first_transition {α : Type} (f : Nat → α) (m n : Nat)
    (le : m ≤ n) (diff : f n ≠ f m) :
    ∃ k, m ≤ k ∧ k < n ∧ f (k+1) ≠ f k ∧ ∀ j, m ≤ j → j ≤ k → f j = f m := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have strict : m < n := by
      have h : n ≠ m := fun e => diff (congrArg f e)
      omega
    by_cases early : ∃ j, m ≤ j ∧ j < n ∧ f j ≠ f m
    · obtain ⟨j,lo,hi,change⟩ := early
      obtain ⟨k,a,b,c,d⟩ := ih j hi lo change
      exact ⟨k,a,by omega,c,d⟩
    · have same (j) (lo : m ≤ j) (hi : j ≤ n-1) : f j = f m :=
        Classical.byContradiction fun e => early ⟨j,lo,by omega,e⟩
      refine ⟨n-1,by omega,by omega,?_,same⟩
      rw [show n-1+1 = n by omega,same (n-1) (by omega) (Nat.le_refl _)]
      exact diff

theorem gb10_sve_mixed_retry_transition {real : Type} [SailReal real]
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
        ∀ (α : Type) (old new : BitVec 64 → α) (m n : Nat), m ≤ n →
          let accesses := ys.map fun q => (q.2.2,addr q,q.2.1)
          let bytes := accesses.flatMap fun a =>
            (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
          let copy := fun (k : Nat) (x : BitVec 64) => if (true,x) ∈ bytes.take k then new x else old x
          let obs := fun mem : BitVec 64 → α => (xs.map addr ++ [va]).map fun x => (x,mem x)
          obs (copy n) ≠ obs (copy m) →
          ∃ k, m ≤ k ∧ k < n ∧ k < ys.length ∧ obs (copy (k+1)) ≠ obs (copy k) ∧
            ∀ j, m ≤ j → j ≤ k → obs (copy j) = obs (copy m)) := by
  intro above above₂ isLoad isStore xs ys addr px py
  obtain ⟨va,vb,u,z,v,t,d,e,byte,ld,st,rule⟩ :=
    gb10_sve_mixed_retry_window H matched host wb aligned view p hp hit ok
      H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above above₂ isLoad isStore px py
  refine ⟨va,vb,u,z,v,t,d,e,byte,ld,st,?_⟩
  intro α old new m n le accesses bytes copy obs diff
  obtain ⟨k,lo,hi,step,earlier⟩ := first_transition (fun i => obs (copy i)) m n le diff
  refine ⟨k,lo,hi,?_,step,earlier⟩
  apply Nat.lt_of_not_ge
  intro past
  apply step
  apply (rule α old new k (k+1) (by omega)).mpr
  intro x _ yes no
  change x ∈ (ys.take (k+1)).map addr at yes
  change x ∉ (ys.take k).map addr at no
  rw [List.take_of_length_le (by omega : ys.length ≤ k+1)] at yes
  rw [List.take_of_length_le past] at no
  exact False.elim (no yes)

end IsaWitness.Chip.GB10
end
