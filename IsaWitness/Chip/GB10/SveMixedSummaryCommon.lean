/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveMixedSequenceExt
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
theorem gb10_sve_mixed_summary_common {real : Type} [SailReal real]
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
        ∀ (α : Type) (old : BitVec 64 → α)
            (left right : List (Nat × (BitVec 64 → α))),
          let accesses := ys.map fun q => (q.2.2,addr q,q.2.1)
          let bytes := accesses.flatMap fun a =>
            (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
          let copy := fun (mem : BitVec 64 → α) (op : Nat × (BitVec 64 → α)) (x : BitVec 64) =>
            if (true,x) ∈ bytes.take op.1 then op.2 x else mem x
          let covers := fun steps : List (Nat × (BitVec 64 → α)) =>
            ∀ x ∈ ys.map addr, ∃ op ∈ steps, x ∈ (ys.take op.1).map addr
          covers left → covers right → left.foldl copy old ≠ right.foldl copy old →
          ∃ (i : Nat) (hi : i < ys.length), ∀ c : α,
            left.foldl copy (fun _ => c) (addr ys[i]) ≠ right.foldl copy (fun _ => c) (addr ys[i])) := by
  intro above above₂ isLoad isStore xs ys addr px py
  obtain ⟨va,vb,u,z,v,t,d,e,byte,ld,st,law⟩ :=
    gb10_sve_mixed_sequence_ext H matched host wb aligned view p hp hit ok
      H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above above₂ isLoad isStore px py
  refine ⟨va,vb,u,z,v,t,d,e,byte,ld,st,?_⟩
  intro α old left right accesses bytes copy covers cl cr diff
  apply Classical.byContradiction
  intro no
  apply diff
  apply (law α old left right).mpr
  intro x written
  have fixed (steps : List (Nat × (BitVec 64 → α))) (a b : BitVec 64 → α)
      (hit : ∃ op ∈ steps, x ∈ (ys.take op.1).map addr) :
      steps.foldl copy a x = steps.foldl copy b x := by
    induction steps generalizing a b with
    | nil => simp at hit
    | cons op tail ih =>
      by_cases later : ∃ r ∈ tail, x ∈ (ys.take r.1).map addr
      · exact ih (copy a op) (copy b op) later
      have now : x ∈ (ys.take op.1).map addr := by
        obtain ⟨r,mem,h⟩ := hit
        rcases List.mem_cons.mp mem with eq | rest
        · exact eq ▸ h
        · exact False.elim (later ⟨r,rest,h⟩)
      have same (u : BitVec 64 → α) : copy u op x = op.2 x :=
        (gb10_sve_store_prefix_mem H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂
          isStore (fun k => BitVec.ofNat 64 (k.getD 0)) u op.2 op.1 x).2.1 now
      have stable (l : List (Nat × (BitVec 64 → α))) (u v : BitVec 64 → α)
          (eq : u x = v x) : l.foldl copy u x = l.foldl copy v x := by
        induction l generalizing u v with
        | nil => exact eq
        | cons r rs step => exact step (copy u r) (copy v r) (by simp only [copy,eq])
      exact stable tail _ _ ((same a).trans (same b).symm)
  apply Classical.byContradiction
  intro neq
  obtain ⟨r,mem,rfl⟩ := List.mem_map.mp written
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp mem
  have seen : addr ys[i] ∈ ys.map addr := List.mem_map.mpr ⟨ys[i],List.getElem_mem hi,rfl⟩
  apply no
  refine ⟨i,hi,?_⟩
  intro c eq
  exact neq ((fixed left old (fun _ => c) (cl _ seen)).trans
    (eq.trans (fixed right (fun _ => c) old (cr _ seen))))

end IsaWitness.Chip.GB10
end
