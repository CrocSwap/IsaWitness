/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveMixedRetryIntersection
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
theorem gb10_sve_mixed_project_both {real : Type} [SailReal real]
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
        ∀ (α : Type) (old left right : BitVec 64 → α) (m n : Nat),
          let accesses := ys.map fun q => (q.2.2,addr q,q.2.1)
          let bytes := accesses.flatMap fun a =>
            (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
          let copy := fun (new : BitVec 64 → α) (x : BitVec 64) => if (true,x) ∈ bytes.take n then new x else old x
          let seen := (xs.take m).map addr ++ [va]
          let covered := (ys.take n).map addr
          let obs := fun mem : BitVec 64 → α => seen.map fun x => (x,mem x)
          let project := fun (v : BitVec 64 → α) x =>
            if x ∈ seen ∧ x ∈ covered then v x else old x
          obs (copy (project left)) = obs (copy left) ∧
          (obs (copy left) = obs (copy right) ↔ project left = project right) ∧
          (project left = project right ↔ ∀ x ∈ seen, x ∈ covered → left x = right x)) := by
  intro above above₂ isLoad isStore xs ys addr px py
  obtain ⟨va,vb,u,z,v,t,d,e,byte,ld,st,_⟩ :=
    gb10_sve_mixed_retry_intersection H matched host wb aligned view p hp hit ok
      H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above above₂ isLoad isStore px py
  refine ⟨va,vb,u,z,v,t,d,e,byte,ld,st,?_⟩
  intro α old left right m n accesses bytes copy seen covered obs project
  have mem (x) : (true,x) ∈ bytes.take n ↔ x ∈ covered :=
    (gb10_sve_store_prefix_mem H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂
      isStore (fun key => BitVec.ofNat 64 (key.getD 0)) old left n x).1
  have compareValues (a b) : obs (copy a) = obs (copy b) ↔
      ∀ x ∈ seen, x ∈ covered → a x = b x := by
    unfold obs
    rw [List.map_inj_left]
    apply forall_congr'
    intro x
    apply forall_congr'
    intro _
    by_cases h : x ∈ covered <;> simp [copy,mem,h]
  have same : project left = project right ↔ ∀ x ∈ seen, x ∈ covered → left x = right x := by
    constructor
    · intro eq x hx hy
      have e := congrFun eq x
      unfold project at e
      rwa [ite_eq_left (And.intro hx hy),ite_eq_left (And.intro hx hy)] at e
    · intro eq
      funext x
      unfold project
      split
      · rename_i h
        exact eq x h.1 h.2
      · rfl
  refine ⟨(compareValues _ _).mpr ?_,(compareValues _ _).trans same.symm,same⟩
  intro x hx hy
  exact ite_eq_left ⟨hx,hy⟩

end IsaWitness.Chip.GB10
end
