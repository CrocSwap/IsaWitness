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
theorem gb10_sve_mixed_project_clamp {real : Type} [SailReal real]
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
        ∀ (α : Type) (old new : BitVec 64 → α) (n k : Nat),
          let accesses := ys.map fun q => (q.2.2,addr q,q.2.1)
          let bytes := accesses.flatMap fun a =>
            (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
          let copy := fun (i : Nat) (v : BitVec 64 → α) (x : BitVec 64) => if (true,x) ∈ bytes.take i then v x else old x
          let obs := fun mem : BitVec 64 → α => (xs.map addr ++ [va]).map fun x => (x,mem x)
          let restricted := fun x => if x ∈ xs.map addr ++ [va] ∧ x ∈ (ys.take n).map addr then new x else old x
          obs (copy k restricted) = obs (copy (min k n) new)) := by
  intro above above₂ isLoad isStore xs ys addr px py
  obtain ⟨va,u,z,d,ld,_,a⟩ := gb10_sve_load_next_va H matched host wb aligned view p hp hit ok above px isLoad
  obtain ⟨vb,v,t,e,byte,st,_,b⟩ :=
    gb10_sve_store_next_va H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above₂ py isStore
  refine ⟨va,vb,u,z,v,t,d,e,byte,ld,st,?_⟩
  intro α old new n k accesses bytes copy obs restricted
  have rule (i : Nat) (value : BitVec 64 → α) (x : BitVec 64) :
      (x ∈ (ys.take i).map addr → copy i value x = value x) ∧
      (x ∉ (ys.take i).map addr → copy i value x = old x) :=
    (gb10_sve_store_prefix_mem H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂
      isStore (fun t => BitVec.ofNat 64 (t.getD 0)) old value i x).2
  have mono {i j : Nat} (le : i ≤ j) : (ys.take i).map addr ⊆ (ys.take j).map addr := by
    have incl : (ys.take i).Sublist (ys.take j) := by
      have eq : (ys.take j).take i = ys.take i := by rw [List.take_take,Nat.min_eq_left le]
      rw [← eq]; exact List.take_sublist ..
    exact (incl.map addr).subset
  apply List.map_congr_left
  intro x hx
  apply congrArg (Prod.mk x)
  by_cases covered : x ∈ (ys.take (min k n)).map addr
  · rw [(rule k restricted x).1 (mono (Nat.min_le_left ..) covered),
        (rule (min k n) new x).1 covered]
    exact ite_eq_left ⟨hx,mono (Nat.min_le_right ..) covered⟩
  rw [(rule (min k n) new x).2 covered]
  by_cases hitK : x ∈ (ys.take k).map addr
  · rw [(rule k restricted x).1 hitK]
    apply ite_eq_right
    intro hn
    rcases Nat.le_total k n with le | le
    · rw [Nat.min_eq_left le] at covered
      exact covered hitK
    · rw [Nat.min_eq_right le] at covered
      exact covered hn.2
  exact (rule k restricted x).2 hitK

end IsaWitness.Chip.GB10
end
