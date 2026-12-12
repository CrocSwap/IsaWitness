/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveLoadNextVA
public import IsaWitness.Chip.GB10.SveStoreNextVA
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
theorem gb10_sve_mixed_values_baselines {real : Type} [SailReal real]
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
        ∀ (α : Type) (a b left right : BitVec 64 → α) (n : Nat),
          let accesses := ys.map fun q => (q.2.2,addr q,q.2.1)
          let bytes := accesses.flatMap fun a =>
            (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
          let copy := fun (old new : BitVec 64 → α) (x : BitVec 64) => if (true,x) ∈ bytes.take n then new x else old x
          let obs := fun mem : BitVec 64 → α => (xs.map addr ++ [va]).map fun x => (x,mem x)
          (obs (copy a left) ≠ obs (copy b right) ↔
            ∃ x ∈ xs.map addr ++ [va],
              (x ∈ (ys.take n).map addr ∧ left x ≠ right x) ∨
              (x ∉ (ys.take n).map addr ∧ a x ≠ b x))) := by
  intro above above₂ isLoad isStore xs ys addr px py
  obtain ⟨va,u,z,d,ld,_,a⟩ := gb10_sve_load_next_va H matched host wb aligned view p hp hit ok above px isLoad
  obtain ⟨vb,v,t,e,byte,st,_,b⟩ :=
    gb10_sve_store_next_va H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above₂ py isStore
  refine ⟨va,vb,u,z,v,t,d,e,byte,ld,st,?_⟩
  intro α a b left right n accesses bytes copy obs
  have rule (old new : BitVec 64 → α) (x : BitVec 64) :
      (x ∈ (ys.take n).map addr → copy old new x = new x) ∧
      (x ∉ (ys.take n).map addr → copy old new x = old x) :=
    (gb10_sve_store_prefix_mem H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂
      isStore (fun k => BitVec.ofNat 64 (k.getD 0)) old new n x).2
  unfold obs
  rw [ne_eq,List.map_inj_left]
  constructor
  · intro diff
    apply Classical.byContradiction
    intro no
    apply diff
    intro x seen
    apply congrArg (Prod.mk x)
    by_cases hit : x ∈ (ys.take n).map addr
    · rw [(rule a left x).1 hit,(rule b right x).1 hit]
      exact Classical.byContradiction (fun neq => no ⟨x,seen,.inl ⟨hit,neq⟩⟩)
    · rw [(rule a left x).2 hit,(rule b right x).2 hit]
      exact Classical.byContradiction (fun neq => no ⟨x,seen,.inr ⟨hit,neq⟩⟩)
  · rintro ⟨x,seen,h⟩ eq
    have val : copy a left x = copy b right x := congrArg Prod.snd (eq x seen)
    rcases h with ⟨hit,neq⟩ | ⟨miss,neq⟩
    · rw [(rule a left x).1 hit,(rule b right x).1 hit] at val
      exact neq val
    · rw [(rule a left x).2 miss,(rule b right x).2 miss] at val
      exact neq val

end IsaWitness.Chip.GB10
end
