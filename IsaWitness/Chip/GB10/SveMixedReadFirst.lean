/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveMixedPrefixReadCheck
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
theorem gb10_sve_mixed_read_first {real : Type} [SailReal real]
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
    (ok₂ : (__TopLevel (real := real) () : SailM Unit) s₂ = .ok () final₂)
    {w₃ : BitVec 32} {s₃ final₃ : State} {c₃ : Translate.Cfg} {acc₃ : AccessDescriptor}
    (H₃ : SveFetchHyp s₃ c₃ acc₃) (matched₃ : MatchesChipFull gb10 s₃.regs)
    (host₃ : Translate.runVal (TranslationRegime EL0) s₃ = some .Regime_EL20) (wb₃ : WBMap s₃)
    (aligned₃ : s₃.regs._PC.toNat % 4 = 0) (view₃ : fetchWord? s₃ s₃.regs._PC = some w₃)
    (p₃ : Pattern model) (hp₃ : p₃ ∈ patterns)
    (hit₃ : w₃ &&& p₃.descriptor.mask = p₃.descriptor.value)
    (ok₃ : (__TopLevel (real := real) () : SailM Unit) s₃ = .ok () final₃) :
    final.regs.PSTATE.EL ≠ EL0 → final₂.regs.PSTATE.EL ≠ EL0 →
    (p.key = ld1bBrKey ∨ p.key = ld1bBiKey) →
    (p₂.key = st1bBrKey ∨ p₂.key = st1bBiKey) →
    final₃.regs.PSTATE.EL ≠ EL0 → (p₃.key = ld1bBrKey ∨ p₃.key = ld1bBiKey) →
    let zs := dataVATraceV3 (eventDelta s₃ final₃)
    let xs := dataVATraceV3 (eventDelta s final)
    let ys := dataVATraceV3 (eventDelta s₂ final₂)
    let addr := fun r : Option Nat × Nat × Bool => BitVec.ofNat 64 (r.1.getD 0)
    0 < zs.length → 0 < xs.length → 0 < ys.length →
    ∃ (va vb vc : BitVec 64) (u z v t u₃ z₃ : State) (d e d₃ : AccessDescriptor) (byte : BitVec 8),
      Mem_read va 1 d u = .error (.User (.Error_ExceptionTaken ())) z ∧
      Mem_read vc 1 d₃ u₃ = .error (.User (.Error_ExceptionTaken ())) z₃ ∧
      Mem_set vb 1 e byte v = .error (.User (.Error_ExceptionTaken ())) t ∧
      (
        ∀ (l r : List (Nat × (BitVec 64 → BitVec 8))),
          let accesses := ys.map fun q => (q.2.2,addr q,q.2.1)
          let bytes := accesses.flatMap fun a =>
            (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
          let copy := fun (mem : BitVec 64 → BitVec 8) (op : Nat × (BitVec 64 → BitVec 8)) (x : BitVec 64) =>
            if (true,x) ∈ bytes.take op.1 then op.2 x else mem x
          let passes := fun seen : List (BitVec 64) =>
            let obs := fun mem : BitVec 64 → BitVec 8 => seen.map fun x => (x,mem x)
            let check := fun steps other : List (Nat × (BitVec 64 → BitVec 8)) =>
              let test := fun b : BitVec 8 => decide (obs (steps.foldl copy (fun _ => b)) = obs (other.foldl copy (fun _ => b)))
              test 0#8 && test 1#8
            (List.range (max l.length r.length)).all (fun i => check (l.take (i+1)) (r.take (i+1)))
          let first := xs.map addr ++ [va]
          let second := zs.map addr ++ [vc]
          let obs := fun (seen : List (BitVec 64)) (mem : BitVec 64 → BitVec 8) =>
            seen.map fun x => (x,mem x)
          let agree := fun seen (n : Nat) old =>
            obs seen ((l.take n).foldl copy old) = obs seen ((r.take n).foldl copy old)
          (passes first = false ∨ passes second = false) →
            ∃ i < max l.length r.length,
              (∃ old, ¬ agree first (i+1) old ∨ ¬ agree second (i+1) old) ∧
              ∀ j ≤ i, ∀ old, agree first j old ∧ agree second j old) := by
  intro above above₂ isLoad isStore above₃ isLoad₃ zs xs ys addr pz px py
  obtain ⟨va,vb,u,z,v,t,d,e,byte,ld,st,a⟩ :=
    gb10_sve_mixed_prefix_read_check H matched host wb aligned view p hp hit ok
      H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above above₂ isLoad isStore px py
  obtain ⟨vc,_,u₃,z₃,_,_,d₃,_,_,ld₃,_,b⟩ :=
    gb10_sve_mixed_prefix_read_check H₃ matched₃ host₃ wb₃ aligned₃ view₃ p₃ hp₃ hit₃ ok₃
      H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above₃ above₂ isLoad₃ isStore pz py
  refine ⟨va,vb,vc,u,z,v,t,u₃,z₃,d,e,d₃,byte,ld,ld₃,st,?_⟩
  intro l r accesses bytes copy passes first second obs agree failure
  let good := fun n => ∀ old, agree first n old ∧ agree second n old
  let limit := max l.length r.length
  have bad : ∃ k ≤ limit, ¬ good k := by
    apply Classical.byContradiction
    intro no
    have allGood (k : Nat) : good k := by
      have early (j) (le : j ≤ limit) : good j :=
        Classical.byContradiction fun h => no ⟨j,le,h⟩
      by_cases h : k ≤ limit
      · exact early k h
      have hl : l.length ≤ limit := Nat.le_max_left _ _
      have hr : r.length ≤ limit := Nat.le_max_right _ _
      have last := early limit (Nat.le_refl _)
      unfold good agree at last ⊢
      rw [List.take_of_length_le hl,List.take_of_length_le hr] at last
      rw [List.take_of_length_le (show l.length ≤ k by omega),
        List.take_of_length_le (show r.length ≤ k by omega)]
      exact last
    have one : passes first = true := (a l r).mpr fun n old => (allGood n old).1
    have two : passes second = true := (b l r).mpr fun n old => (allGood n old).2
    simp [one,two] at failure
  have least (k : Nat) (fail : ¬ good k) : ∃ i < k, ¬ good (i+1) ∧ ∀ j ≤ i, good j := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      cases k with
      | zero => exact (fail (fun _ => ⟨rfl,rfl⟩)).elim
      | succ k =>
        by_cases ex : ∃ j ≤ k, ¬ good j
        · obtain ⟨j,le,hj⟩ := ex
          obtain ⟨i,hi,rest⟩ := ih j (by omega) hj
          exact ⟨i,by omega,rest⟩
        · exact ⟨k,by omega,fail,fun j le => Classical.byContradiction fun h => ex ⟨j,le,h⟩⟩
  obtain ⟨k,le,hk⟩ := bad
  obtain ⟨i,hi,miss,prior⟩ := least k hk
  refine ⟨i,Nat.lt_of_lt_of_le hi le,?_,prior⟩
  obtain ⟨old,h⟩ := Classical.not_forall.mp miss
  refine ⟨old,?_⟩
  by_cases one : agree first (i+1) old
  · exact .inr fun two => h ⟨one,two⟩
  · exact .inl one

end IsaWitness.Chip.GB10
end
