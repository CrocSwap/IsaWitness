/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveMixedSequenceSafe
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
private theorem first_bad {α : Type} (P : α → Prop) (xs : List α)
    (bad : ¬ ∀ x ∈ xs, P x) :
    ∃ pre x post, xs = pre ++ x :: post ∧ (∀ y ∈ pre, P y) ∧ ¬ P x := by
  induction xs with
  | nil => simp at bad
  | cons a xs ih =>
    by_cases h : P a
    · have rest : ¬ ∀ x ∈ xs, P x := by
        intro all
        apply bad
        intro x hx
        rcases List.mem_cons.mp hx with eq | mem
        · exact eq.symm ▸ h
        · exact all x mem
      obtain ⟨pre,x,post,eq,safe,no⟩ := ih rest
      refine ⟨a :: pre,x,post,by rw [eq]; rfl,?_,no⟩
      intro y hy
      rcases List.mem_cons.mp hy with e | mem
      · exact e.symm ▸ h
      · exact safe y mem
    · exact ⟨[],a,xs,rfl,by simp,h⟩

theorem gb10_sve_mixed_sequence_first {real : Type} [SailReal real]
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
        ∀ (α : Type) (old : BitVec 64 → α) (steps : List (Nat × (BitVec 64 → α))),
          let accesses := ys.map fun q => (q.2.2,addr q,q.2.1)
          let bytes := accesses.flatMap fun a =>
            (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
          let copy := fun (mem : BitVec 64 → α) (op : Nat × (BitVec 64 → α)) (x : BitVec 64) =>
            if (true,x) ∈ bytes.take op.1 then op.2 x else mem x
          let obs := fun mem : BitVec 64 → α => (xs.map addr ++ [va]).map fun x => (x,mem x)
          obs (steps.foldl copy old) ≠ obs old →
          ∃ (pre : List (Nat × (BitVec 64 → α))) (op : Nat × (BitVec 64 → α)) (post : List (Nat × (BitVec 64 → α))), steps = pre ++ op :: post ∧
            (∀ k, obs ((pre.take k).foldl copy old) = obs old) ∧
            ∃ x ∈ xs.map addr ++ [va], x ∈ (ys.take op.1).map addr ∧
              op.2 x ≠ old x ∧ obs (copy (pre.foldl copy old) op) ≠ obs old) := by
  intro above above₂ isLoad isStore xs ys addr px py
  obtain ⟨va,vb,u,z,v,t,d,e,byte,ld,st,law⟩ :=
    gb10_sve_mixed_sequence_safe H matched host wb aligned view p hp hit ok
      H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above above₂ isLoad isStore px py
  refine ⟨va,vb,u,z,v,t,d,e,byte,ld,st,?_⟩
  intro α old steps accesses bytes copy obs diff
  let safe := fun op : Nat × (BitVec 64 → α) =>
    ∀ x ∈ xs.map addr ++ [va], x ∈ (ys.take op.1).map addr → op.2 x = old x
  obtain ⟨pre,op,post,eq,good,no⟩ := first_bad safe steps (fun h => diff (law α old steps h))
  refine ⟨pre,op,post,eq,fun k => law α old (pre.take k) (fun a ha => good a (List.mem_of_mem_take ha)),?_⟩
  unfold safe at no
  obtain ⟨x,h⟩ := Classical.not_forall.mp no
  have hx : x ∈ xs.map addr ++ [va] := Classical.byContradiction (fun nh => h (fun mem => False.elim (nh mem)))
  have hy : x ∈ (ys.take op.1).map addr := Classical.byContradiction (fun nh => h (fun _ mem => False.elim (nh mem)))
  have ne : op.2 x ≠ old x := fun same => h (fun _ _ => same)
  refine ⟨x,hx,hy,ne,?_⟩
  intro equal
  have hitAt : (true,x) ∈ bytes.take op.1 :=
    (gb10_sve_store_prefix_mem H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂
      isStore (fun a => BitVec.ofNat 64 (a.getD 0)) old op.2 op.1 x).1.mpr hy
  have point : copy (pre.foldl copy old) op x = old x :=
    congrArg Prod.snd (List.map_inj_left.mp equal x hx)
  exact ne ((show copy (pre.foldl copy old) op x = op.2 x from ite_eq_left hitAt).symm.trans point)

end IsaWitness.Chip.GB10
end
