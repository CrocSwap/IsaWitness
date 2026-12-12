/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveLoadNextVA
public import IsaWitness.Chip.GB10.SveStoreNextVA
public import IsaWitness.Chip.GB10.SveTraceDistance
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
private theorem one_index {α β : Type} (keys : List α) (xs : List (Bool × α))
    [DecidableEq α] (old new : α → β) (n : Nat) (unique : keys.Nodup) :
    let get := fun k (x : α) => if (true,x) ∈ xs.take k then new x else old x
    let obs := fun k => keys.map fun x => (x,get k x)
    obs (n+1) ≠ obs n →
    ∃ (i : Nat) (hi : i < keys.length), get (n+1) keys[i] ≠ get n keys[i] ∧
      ∀ j (hj : j < keys.length), j ≠ i → get (n+1) keys[j] = get n keys[j] := by
  intro get obs diff
  have lim : n < xs.length := by
    apply Nat.lt_of_not_ge
    intro le
    apply diff
    simp [obs,get,List.take_of_length_le le,List.take_of_length_le (Nat.le_succ_of_le le)]
  have single (x : α) (neq : get (n+1) x ≠ get n x) : (true,x) = xs[n] := by
    apply Classical.byContradiction
    intro no
    apply neq
    unfold get
    rw [List.take_succ_eq_append_getElem lim]
    simp only [List.mem_append,List.mem_singleton,no,or_false]
  have changed : ∃ x ∈ keys, get (n+1) x ≠ get n x := by
    apply Classical.byContradiction
    intro no
    apply diff
    apply List.map_inj_left.mpr
    intro x hx
    exact congrArg (Prod.mk x) (Classical.byContradiction (fun neq => no ⟨x,hx,neq⟩))
  obtain ⟨x,hx,neq⟩ := changed
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
  refine ⟨i,hi,neq,?_⟩
  intro j hj ne
  apply Classical.byContradiction
  intro bad
  exact ne (unique.getElem_inj.mp (congrArg Prod.snd ((single _ bad).trans (single _ neq).symm)))

theorem gb10_sve_mixed_retry_single {real : Type} [SailReal real]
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
        ∀ (α : Type) (old new : BitVec 64 → α) (n : Nat),
          let accesses := ys.map fun q => (q.2.2,addr q,q.2.1)
          let bytes := accesses.flatMap fun a =>
            (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
          let keys := xs.map addr ++ [va]
          let get := fun k (x : BitVec 64) => if (true,x) ∈ bytes.take k then new x else old x
          let obs := fun k => keys.map fun x => (x,get k x)
          obs (n+1) ≠ obs n →
          ∃ (i : Nat) (hi : i < keys.length), get (n+1) keys[i] ≠ get n keys[i] ∧
            ∀ j (hj : j < keys.length), j ≠ i → get (n+1) keys[j] = get n keys[j]) := by
  intro above above₂ isLoad isStore xs ys addr px py
  obtain ⟨va,u,z,d,ld,_,a⟩ := gb10_sve_load_next_va H matched host wb aligned view p hp hit ok above px isLoad
  obtain ⟨vb,v,t,e,byte,st,_,b⟩ :=
    gb10_sve_store_next_va H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above₂ py isStore
  refine ⟨va,vb,u,z,v,t,d,e,byte,ld,st,?_⟩
  intro α old new n accesses bytes keys
  apply one_index keys bytes old new n
  apply List.nodup_append.mpr
  refine ⟨?_,by simp,?_⟩
  · have trace : xs.Pairwise (fun x y =>
        0 < (addr y - addr x).toNat ∧ (addr y - addr x).toNat ≤ 15) :=
      gb10_sve_trace_distance H matched host wb aligned view p hp hit ok
    rw [List.Nodup,List.pairwise_map]
    refine trace.imp ?_
    intro x y gap eq
    have positive := gap.1
    rw [eq,BitVec.sub_self] at positive
    contradiction
  · intro x seen y mem eq
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp seen
    have same : addr r = va := eq.trans (List.mem_singleton.mp mem)
    have positive : 0 < (va - addr r).toNat := (a r hr).1
    rw [same,BitVec.sub_self] at positive
    contradiction

end IsaWitness.Chip.GB10
end
