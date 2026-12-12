/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveMixedCommute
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
theorem gb10_sve_mixed_sequence_set {real : Type} [SailReal real]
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
        ∀ (α : Type) (old : BitVec 64 → α) (steps other : List (Nat × (BitVec 64 → α))),
          let accesses := ys.map fun q => (q.2.2,addr q,q.2.1)
          let bytes := accesses.flatMap fun a =>
            (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
          let copy := fun (mem : BitVec 64 → α) (op : Nat × (BitVec 64 → α)) (x : BitVec 64) =>
            if (true,x) ∈ bytes.take op.1 then op.2 x else mem x
          let obs := fun mem : BitVec 64 → α => (xs.map addr ++ [va]).map fun x => (x,mem x)
          (∀ op, op ∈ steps ↔ op ∈ other) →
          (∀ a ∈ steps, ∀ b ∈ steps, ∀ x ∈ xs.map addr ++ [va],
            x ∈ (ys.take a.1).map addr → x ∈ (ys.take b.1).map addr → a.2 x = b.2 x) →
          obs (steps.foldl copy old) = obs (other.foldl copy old)) := by
  intro above above₂ isLoad isStore xs ys addr px py
  obtain ⟨va,vb,u,z,v,t,d,e,byte,ld,st,_⟩ :=
    gb10_sve_mixed_commute H matched host wb aligned view p hp hit ok
      H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above above₂ isLoad isStore px py
  refine ⟨va,vb,u,z,v,t,d,e,byte,ld,st,?_⟩
  intro α old steps other accesses bytes copy obs members agree
  unfold obs
  rw [List.map_inj_left]
  intro x hx
  apply congrArg (Prod.mk x)
  have source (ops : List (Nat × (BitVec 64 → α))) (mem : BitVec 64 → α) :
      (ops.foldl copy mem x = mem x ∧ ∀ op ∈ ops, x ∉ (ys.take op.1).map addr) ∨
      ∃ op ∈ ops, x ∈ (ys.take op.1).map addr ∧ ops.foldl copy mem x = op.2 x := by
    induction ops generalizing mem with
    | nil => exact Or.inl ⟨rfl,by simp⟩
    | cons a rest ih =>
      rw [List.foldl_cons]
      rcases ih (copy mem a) with ⟨eq,miss⟩ | ⟨op,h,covered,eq⟩
      · have rule : (x ∈ (ys.take a.1).map addr → copy mem a x = a.2 x) ∧
            (x ∉ (ys.take a.1).map addr → copy mem a x = mem x) :=
          (gb10_sve_store_prefix_mem H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂
            isStore (fun y => BitVec.ofNat 64 (y.getD 0)) mem a.2 a.1 x).2
        by_cases hit : x ∈ (ys.take a.1).map addr
        · exact Or.inr ⟨a,List.mem_cons_self,hit,eq.trans (rule.1 hit)⟩
        refine Or.inl ⟨eq.trans (rule.2 hit),?_⟩
        intro op h
        rcases List.mem_cons.mp h with rfl | mem
        · exact hit
        exact miss op mem
      · exact Or.inr ⟨op,List.mem_cons_of_mem _ h,covered,eq⟩
  rcases source steps old with ⟨l,noL⟩ | ⟨a,ha,ca,l⟩ <;>
    rcases source other old with ⟨r,noR⟩ | ⟨b,hb,cb,r⟩
  · exact l.trans r.symm
  · exact False.elim (noL b ((members b).mpr hb) cb)
  · exact False.elim (noR a ((members a).mp ha) ca)
  · exact l.trans ((agree a ha b ((members b).mpr hb) x hx ca cb).trans r.symm)
end IsaWitness.Chip.GB10
end
