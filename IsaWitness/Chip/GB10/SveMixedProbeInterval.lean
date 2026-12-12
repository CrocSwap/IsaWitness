/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveMixedRetryWindow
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
private theorem constant_between {β : Type} (f : Nat → β) (m n : Nat) (le : m ≤ n)
    (same : ∀ i, m ≤ i → i < n → f (i+1) = f i) : f n = f m := by
  induction n with
  | zero => have eq : m = 0 := by omega
            rw [eq]
  | succ n ih =>
    by_cases lo : m ≤ n
    · exact (same n lo (Nat.lt_succ_self n)).trans (ih lo fun i h l => same i h (by omega))
    · have eq : m = n+1 := by omega
      rw [eq]

theorem gb10_sve_mixed_probe_interval {real : Type} [SailReal real]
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
        ∀ (α : Type) [DecidableEq α] (old new : BitVec 64 → α) (m n : Nat), m ≤ n →
          let accesses := ys.map fun q => (q.2.2,addr q,q.2.1)
          let bytes := accesses.flatMap fun a =>
            (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
          let copy := fun (k : Nat) (x : BitVec 64) => if (true,x) ∈ bytes.take k then new x else old x
          let obs := fun mem : BitVec 64 → α => (xs.map addr ++ [va]).map fun x => (x,mem x)
          let changes := (List.range n).filter fun i => decide (obs (copy (i+1)) ≠ obs (copy i))
          (obs (copy n) = obs (copy m) ↔ ∀ i ∈ changes, i < m)) := by
  intro above above₂ isLoad isStore xs ys addr px py
  obtain ⟨va,vb,u,z,v,t,d,e,byte,ld,st,law⟩ :=
    gb10_sve_mixed_retry_window H matched host wb aligned view p hp hit ok
      H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above above₂ isLoad isStore px py
  refine ⟨va,vb,u,z,v,t,d,e,byte,ld,st,?_⟩
  intro α inst old new m n le accesses bytes copy obs changes
  have sub {i j : Nat} (h : i ≤ j) {x : BitVec 64}
      (hx : x ∈ (ys.take i).map addr) : x ∈ (ys.take j).map addr := by
    obtain ⟨r,hr,eq⟩ := List.mem_map.mp hx
    exact List.mem_map.mpr ⟨r,(List.take_prefix_take_left h).subset hr,eq⟩
  constructor
  · intro eq i hi
    obtain ⟨lim,diff⟩ := List.mem_filter.mp hi
    have lt := List.mem_range.mp lim
    apply Nat.lt_of_not_ge
    intro lo
    apply of_decide_eq_true diff
    apply (law α old new i (i+1) (Nat.le_succ i)).mpr
    intro x seen written miss
    exact (law α old new m n le).mp eq x seen (sub lt written) (fun h => miss (sub lo h))
  · intro no
    apply constant_between (fun i => obs (copy i)) m n le
    intro i lo hi
    apply Classical.byContradiction
    intro diff
    exact Nat.not_lt_of_ge lo (no i (List.mem_filter.mpr ⟨List.mem_range.mpr hi,decide_eq_true diff⟩))

end IsaWitness.Chip.GB10
end
