/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveMixedSequenceSummary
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
theorem gb10_sve_mixed_summary_project {real : Type} [SailReal real]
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
        ∀ (α : Type) (fallback : BitVec 64 → α) (steps : List (Nat × (BitVec 64 → α))),
          let accesses := ys.map fun q => (q.2.2,addr q,q.2.1)
          let bytes := accesses.flatMap fun a =>
            (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
          let copy := fun (mem : BitVec 64 → α) (op : Nat × (BitVec 64 → α)) (x : BitVec 64) =>
            if (true,x) ∈ bytes.take op.1 then op.2 x else mem x
          let largest := (steps.map Prod.fst).foldr max 0
          let seen := xs.map addr ++ [va]
          let project := fun (op : Nat × (BitVec 64 → α)) =>
            (op.1,fun x => if x ∈ seen then op.2 x else fallback x)
          let obs := fun mem : BitVec 64 → α => seen.map fun x => (x,mem x)
          ∃ payload : BitVec 64 → α,
            (∀ x, ¬ (x ∈ seen ∧ x ∈ (ys.take largest).map addr) → payload x = fallback x) ∧
            ∀ old, (steps.map project).foldl copy old = copy old (largest,payload) ∧
              obs (steps.foldl copy old) = obs (copy old (largest,payload))) := by
  intro above above₂ isLoad isStore xs ys addr px py
  obtain ⟨va,vb,u,z,v,t,d,e,byte,ld,st,law⟩ :=
    gb10_sve_mixed_sequence_summary H matched host wb aligned view p hp hit ok
      H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above above₂ isLoad isStore px py
  refine ⟨va,vb,u,z,v,t,d,e,byte,ld,st,?_⟩
  intro α fallback steps accesses bytes copy largest seen project obs
  let projected := fun old => (steps.map project).foldl copy old
  obtain ⟨p,same⟩ := law α fallback (steps.map project)
  have lengths : (steps.map project).map Prod.fst = steps.map Prod.fst := by
    rw [List.map_map]
    rfl
  have summary (old) : projected old = copy old (largest,p) := by
    have eq := same old
    rw [lengths] at eq
    exact eq
  refine ⟨projected fallback,?_,?_⟩
  · intro x outside
    by_cases hx : x ∈ seen
    · have miss : (true,x) ∉ bytes.take largest := by
        intro h
        apply outside
        exact ⟨hx,(gb10_sve_store_prefix_mem H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂
          isStore (fun key => BitVec.ofNat 64 (key.getD 0)) fallback p largest x).1.mp h⟩
      rw [summary]
      exact ite_eq_right miss
    · have unchanged (ops : List (Nat × (BitVec 64 → α))) (old : BitVec 64 → α)
          (h : old x = fallback x) : (ops.map project).foldl copy old x = fallback x := by
        induction ops generalizing old with
        | nil => exact h
        | cons op rest ih =>
          rw [List.map_cons,List.foldl_cons]
          apply ih
          simp only [copy,project,ite_eq_right hx,h,ite_self]
      exact unchanged steps fallback rfl
  · intro old
    have finalEq : projected old = copy old (largest,projected fallback) := by
      rw [summary old,summary fallback]
      funext x
      by_cases h : (true,x) ∈ bytes.take largest <;> simp only [copy,h,ite_true,ite_false]
    refine ⟨finalEq,?_⟩
    rw [← finalEq]
    unfold obs
    apply List.map_congr_left
    intro x hx
    apply congrArg (Prod.mk x)
    have preserve (ops : List (Nat × (BitVec 64 → α))) (a b : BitVec 64 → α)
        (h : a x = b x) : ops.foldl copy a x = (ops.map project).foldl copy b x := by
      induction ops generalizing a b with
      | nil => exact h
      | cons op rest ih =>
        rw [List.map_cons,List.foldl_cons,List.foldl_cons]
        apply ih
        simp only [copy,project,ite_eq_left hx,h]
    exact preserve steps old old rfl

end IsaWitness.Chip.GB10
end
