/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveMixedLastWriter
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
private theorem greatest_entry {α : Type} (f : α → Nat) (xs : List α) (hne : xs ≠ []) :
    ∃ a ∈ xs, ∀ b ∈ xs, f b ≤ f a := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    by_cases h : xs = []
    · subst xs; exact ⟨a,List.mem_cons_self,by simp⟩
    obtain ⟨b,hb,largest⟩ := ih h
    rcases Nat.le_total (f a) (f b) with hab | hba
    · exact ⟨b,List.mem_cons_of_mem _ hb,by simpa only [List.forall_mem_cons] using And.intro hab largest⟩
    · refine ⟨a,List.mem_cons_self,?_⟩
      intro c hc
      rcases List.mem_cons.mp hc with e | mem
      · rw [e]; exact Nat.le_refl _
      · exact Nat.le_trans (largest c mem) hba

theorem gb10_sve_mixed_sequence_longest {real : Type} [SailReal real]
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
        ∀ (α : Type) (old : BitVec 64 → α) (updates : List (Nat × (BitVec 64 → α))),
          let accesses := ys.map fun q => (q.2.2,addr q,q.2.1)
          let bytes := accesses.flatMap fun a =>
            (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
          let applyCut := fun (mem : BitVec 64 → α) (op : Nat × (BitVec 64 → α)) (x : BitVec 64) =>
            if (true,x) ∈ bytes.take op.1 then op.2 x else mem x
          let obs := fun mem : BitVec 64 → α => (xs.map addr ++ [va]).map fun x => (x,mem x)
          updates ≠ [] →
          (∀ a ∈ updates, ∀ b ∈ updates, ∀ x ∈ xs.map addr ++ [va],
            x ∈ (ys.take a.1).map addr → x ∈ (ys.take b.1).map addr → a.2 x = b.2 x) →
          ∃ op ∈ updates, (∀ a ∈ updates, a.1 ≤ op.1) ∧
            obs (updates.foldl applyCut old) = obs (applyCut old op)) := by
  intro above above₂ isLoad isStore xs ys addr px py
  obtain ⟨va,vb,u,z,v,t,d,e,byte,ld,st,law⟩ :=
    gb10_sve_mixed_last_writer H matched host wb aligned view p hp hit ok
      H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above above₂ isLoad isStore px py
  refine ⟨va,vb,u,z,v,t,d,e,byte,ld,st,?_⟩
  intro α old updates accesses bytes applyCut obs ne agree
  obtain ⟨op,mem,largest⟩ := greatest_entry Prod.fst updates ne
  refine ⟨op,mem,largest,(law α old updates).trans ?_⟩
  apply List.map_congr_left
  intro x hx
  apply congrArg (Prod.mk x)
  let covers := fun a : Nat × (BitVec 64 → α) => decide (x ∈ (ys.take a.1).map addr)
  change ((updates.reverse.find? covers).map (fun a => a.2 x)).getD (old x) = applyCut old op x
  have hitAt : (true,x) ∈ bytes.take op.1 ↔ x ∈ (ys.take op.1).map addr :=
    (gb10_sve_store_prefix_mem H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂
      isStore (fun a => BitVec.ofNat 64 (a.getD 0)) old op.2 op.1 x).1
  cases found : updates.reverse.find? covers with
  | none =>
    have no := List.find?_eq_none.mp found op (List.mem_reverse.mpr mem)
    exact (ite_eq_right (fun h => no (decide_eq_true (hitAt.mp h)))).symm
  | some a =>
    have ha := List.mem_reverse.mp (List.mem_of_find?_eq_some found)
    have test := List.find?_some found
    have ax : x ∈ (ys.take a.1).map addr := of_decide_eq_true test
    have ox := ((List.take_sublist_take_left (l := ys) (largest a ha)).map addr).subset ax
    exact (agree a ha op mem x hx ax ox).trans (ite_eq_left (hitAt.mpr ox)).symm

end IsaWitness.Chip.GB10
end
