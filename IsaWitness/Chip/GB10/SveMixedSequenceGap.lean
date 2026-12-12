/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveMixedPendingSplit
public import IsaWitness.Chip.GB10.SveLoadNextVA
public import IsaWitness.Chip.GB10.SveStorePrefixMem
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
theorem gb10_sve_mixed_sequence_gap {real : Type} [SailReal real]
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
    0 < xs.length → ys.length = 15 →
    ∃ (va vb : BitVec 64) (u z v t : State) (d e : AccessDescriptor) (byte : BitVec 8),
      Mem_read va 1 d u = .error (.User (.Error_ExceptionTaken ())) z ∧
      Mem_set vb 1 e byte v = .error (.User (.Error_ExceptionTaken ())) t ∧
      ((vb - va).toNat = 15 →
        ∀ (α : Type) (old : BitVec 64 → α),
          let accesses := ys.map fun q => (q.2.2,addr q,q.2.1)
          let bytes := accesses.flatMap fun a =>
            (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
          let copy := fun (mem : BitVec 64 → α) (op : Nat × (BitVec 64 → α)) (x : BitVec 64) =>
            if (true,x) ∈ bytes.take op.1 then op.2 x else mem x
          ∀ (pre post : List (Nat × (BitVec 64 → α))) (last : Nat × (BitVec 64 → α)),
            0 < last.1 → (∀ op ∈ post, op.1 = 0) →
            let result := (pre ++ last :: post).foldl copy old
            result va = last.2 va ∧ ∀ r ∈ xs, result (addr r) = old (addr r)) := by
  intro above above₂ isLoad isStore xs ys addr px py
  obtain ⟨va,vb,u,z,v,t,d,e,byte,ld,st,rule⟩ :=
    gb10_sve_mixed_pending_split H matched host wb aligned view p hp hit ok
      H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above above₂ isLoad isStore px py
  refine ⟨va,vb,u,z,v,t,d,e,byte,ld,st,?_⟩
  intro gap α old accesses bytes copy pre post last pos empty result
  have zero (base) (op : Nat × (BitVec 64 → α)) (h : op.1 = 0) : copy base op = base := by
    funext x
    simp [copy,h]
  have skip (tail : List (Nat × (BitVec 64 → α))) (base : BitVec 64 → α)
      (hz : ∀ op ∈ tail, op.1 = 0) : tail.foldl copy base = base := by
    induction tail with
    | nil => rfl
    | cons op rest ih =>
      rw [List.foldl_cons,zero base op (hz op List.mem_cons_self)]
      exact ih fun q h => hz q (List.mem_cons_of_mem _ h)
  constructor
  · unfold result
    rw [List.foldl_append,List.foldl_cons,skip post _ empty]
    exact (rule gap α (pre.foldl copy old) last.2 last.1 pos).1
  · intro r hr
    have preserve (ops : List (Nat × (BitVec 64 → α))) (base : BitVec 64 → α) :
        ops.foldl copy base (addr r) = base (addr r) := by
      induction ops generalizing base with
      | nil => rfl
      | cons op rest ih =>
        rw [List.foldl_cons,ih]
        by_cases h : op.1 = 0
        · rw [zero base op h]
        · exact (rule gap α base op.2 op.1 (Nat.pos_of_ne_zero h)).2 r hr
    exact preserve _ old

end IsaWitness.Chip.GB10
end
