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
theorem gb10_sve_mixed_sequence_repair {real : Type} [SailReal real]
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
        ∀ (α : Type) (old : BitVec 64 → α) (steps later : List (Nat × (BitVec 64 → α))),
          let accesses := ys.map fun q => (q.2.2,addr q,q.2.1)
          let bytes := accesses.flatMap fun a =>
            (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
          let copy := fun (mem : BitVec 64 → α) (op : Nat × (BitVec 64 → α)) (x : BitVec 64) =>
            if (true,x) ∈ bytes.take op.1 then op.2 x else mem x
          let obs := fun mem : BitVec 64 → α => (xs.map addr ++ [va]).map fun x => (x,mem x)
          let mid := steps.foldl copy old
          obs mid ≠ obs old → obs ((steps ++ later).foldl copy old) = obs old →
            ∃ x ∈ xs.map addr ++ [va], mid x ≠ old x ∧
              ∃ op ∈ later, x ∈ (ys.take op.1).map addr ∧ op.2 x = old x) := by
  intro above above₂ isLoad isStore xs ys addr px py
  obtain ⟨va,vb,u,z,v,t,d,e,byte,ld,st,_⟩ :=
    gb10_sve_mixed_retry_intersection H matched host wb aligned view p hp hit ok
      H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above above₂ isLoad isStore px py
  refine ⟨va,vb,u,z,v,t,d,e,byte,ld,st,?_⟩
  intro α old steps later accesses bytes copy obs mid diff restored
  have witness : ∃ x ∈ xs.map addr ++ [va], mid x ≠ old x := by
    apply Classical.byContradiction
    intro no
    apply diff
    unfold obs
    rw [List.map_inj_left]
    intro x hx
    exact congrArg (Prod.mk x) (Classical.byContradiction fun ne => no ⟨x,hx,ne⟩)
  obtain ⟨x,hx,ne⟩ := witness
  refine ⟨x,hx,ne,?_⟩
  rw [List.foldl_append] at restored
  have finalEq : later.foldl copy mid x = old x :=
    congrArg Prod.snd (List.map_inj_left.mp restored x hx)
  suffices ∀ mem : BitVec 64 → α, mem x ≠ old x → later.foldl copy mem x = old x →
      ∃ op ∈ later, x ∈ (ys.take op.1).map addr ∧ op.2 x = old x from this mid ne finalEq
  clear restored finalEq
  induction later with
  | nil => exact fun _ miss eq => False.elim (miss eq)
  | cons op rest ih =>
    intro mem miss eq
    by_cases fixed : copy mem op x = old x
    · have rule := (gb10_sve_store_prefix_mem H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂
        isStore (fun a => BitVec.ofNat 64 (a.getD 0)) mem op.2 op.1 x).2
      have covered : x ∈ (ys.take op.1).map addr :=
        Classical.byContradiction fun no => miss ((rule.2 no).symm.trans fixed)
      exact ⟨op,List.mem_cons_self,covered,(rule.1 covered).symm.trans fixed⟩
    · obtain ⟨q,hq,good⟩ := ih (copy mem op) fixed eq
      exact ⟨q,List.mem_cons_of_mem _ hq,good⟩
end IsaWitness.Chip.GB10
end
