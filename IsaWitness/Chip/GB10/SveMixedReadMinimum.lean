/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveMixedReadRedundant
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Cycle.OutcomeDefs
public import IsaWitness.Chip.GB10.SveTraceDistance
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Leak IsaWitness.Std.Exception.SvcDecode
set_option autoImplicit false
set_option maxRecDepth 16000
theorem gb10_sve_mixed_read_minimum {real : Type} [SailReal real]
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
          let accesses := ys.map fun q => (q.2.2,addr q,q.2.1)
          let bytes := accesses.flatMap fun a =>
            (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
          let copy := fun (mem : BitVec 64 → BitVec 8) (op : Nat × (BitVec 64 → BitVec 8)) (x : BitVec 64) =>
            if (true,x) ∈ bytes.take op.1 then op.2 x else mem x
          let passes := fun (seen : List (BitVec 64)) (l r : List (Nat × (BitVec 64 → BitVec 8))) =>
            let obs := fun mem : BitVec 64 → BitVec 8 => seen.map fun x => (x,mem x)
            let check := fun steps other : List (Nat × (BitVec 64 → BitVec 8)) =>
              let test := fun b : BitVec 8 => decide (obs (steps.foldl copy (fun _ => b)) = obs (other.foldl copy (fun _ => b)))
              test 0#8 && test 1#8
            (List.range (max l.length r.length)).all (fun i => check (l.take (i+1)) (r.take (i+1)))
          ∀ (sets : List (List (BitVec 64))) (k : Nat), (∀ s ∈ sets, s.length ≤ k) →
            (∀ l r, (∀ s ∈ sets, passes s l r = true) →
              ∀ n old, (l.take n).foldl copy old = (r.take n).foldl copy old) →
            ys.length ≤ sets.length * k ∧ 0 < k ∧ (ys.length - 1) / k + 1 ≤ sets.length) := by
  intro above above₂ isLoad isStore xs ys addr px py
  obtain ⟨va,vb,u,z,v,t,d,e,byte,ld,st,law⟩ :=
    gb10_sve_mixed_read_redundant H matched host wb aligned view p hp hit ok
      H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above above₂ isLoad isStore px py
  refine ⟨va,vb,u,z,v,t,d,e,byte,ld,st,?_⟩
  intro accesses bytes copy passes sets k size complete
  have redundant : ∀ l r, (∀ s ∈ sets, passes s l r = true) →
      passes (ys.map addr) l r = true := by
    intro l r h
    have eq := complete l r h
    simp only [passes,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    intro i _
    rw [eq,eq]
    exact ⟨rfl,rfl⟩
  have incl : ys.map addr ⊆ sets.flatten := fun x hx =>
    (law sets (ys.map addr)).mp redundant x hx hx
  have order : ys.Pairwise (fun x y =>
      0 < (addr y - addr x).toNat ∧ (addr y - addr x).toNat ≤ 15) :=
    gb10_sve_trace_distance H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂
  have unique : (ys.map addr).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    refine order.imp ?_
    intro u v h eq
    have pos := h.1
    rw [eq,BitVec.sub_self] at pos
    contradiction
  have cap (ss : List (List (BitVec 64))) (bound : ∀ s ∈ ss, s.length ≤ k) :
      ss.flatten.length ≤ ss.length * k := by
    induction ss with
    | nil => simp
    | cons s rest ih =>
      have h := bound s List.mem_cons_self
      have tail := ih fun q hq => bound q (List.mem_cons_of_mem _ hq)
      rw [List.flatten_cons,List.length_append,List.length_cons,Nat.succ_mul]
      omega
  have len := Nat.le_trans (unique.length_le_of_subset incl) (cap sets size)
  rw [List.length_map] at len
  have pos : 0 < k := by
    by_cases h : k = 0
    · rw [h,Nat.mul_zero] at len
      omega
    · omega
  refine ⟨len,pos,?_⟩
  exact (Nat.div_lt_iff_lt_mul pos).mpr (by omega)

end IsaWitness.Chip.GB10
end
