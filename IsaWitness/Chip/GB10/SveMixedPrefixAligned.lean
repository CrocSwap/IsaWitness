/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveMixedPrefixCheck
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
theorem gb10_sve_mixed_prefix_aligned {real : Type} [SailReal real]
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
        ∀ (l r a b : List (Nat × (BitVec 64 → BitVec 8))),
          let accesses := ys.map fun q => (q.2.2,addr q,q.2.1)
          let bytes := accesses.flatMap fun a =>
            (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
          let copy := fun (mem : BitVec 64 → BitVec 8) (op : Nat × (BitVec 64 → BitVec 8)) (x : BitVec 64) =>
            if (true,x) ∈ bytes.take op.1 then op.2 x else mem x
          let check := fun steps other : List (Nat × (BitVec 64 → BitVec 8)) =>
            let test := fun b : BitVec 8 => ys.map fun row =>
              (steps.foldl copy (fun _ => b) (addr row),other.foldl copy (fun _ => b) (addr row))
            ((test 0#8 ++ test 1#8).all fun pair => pair.1 == pair.2)
          let limit := max l.length r.length
          let pad := fun ops : List (Nat × (BitVec 64 → BitVec 8)) =>
            ops ++ List.replicate (limit - ops.length) (0,fun _ => 0#8)
          let pass := fun u v : List (Nat × (BitVec 64 → BitVec 8)) =>
            (List.range (max u.length v.length)).all (fun i => check (u.take (i+1)) (v.take (i+1))) = true
          (pass (pad l ++ a) (pad r ++ b) ↔ pass l r ∧
            ∀ n old, (a.take n).foldl copy (l.foldl copy old) =
              (b.take n).foldl copy (r.foldl copy old)) ∧
          (pass l r → pass a b → pass (pad l ++ a) (pad r ++ b))) := by
  intro above above₂ isLoad isStore xs ys addr px py
  obtain ⟨va,vb,u,z,v,t,d,e,byte,ld,st,law⟩ :=
    gb10_sve_mixed_prefix_check H matched host wb aligned view p hp hit ok
      H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above above₂ isLoad isStore px py
  refine ⟨va,vb,u,z,v,t,d,e,byte,ld,st,?_⟩
  intro l r a b accesses bytes copy check limit pad pass
  have zeros (k : Nat) (old : BitVec 64 → BitVec 8) :
      (List.replicate k (0,fun _ : BitVec 64 => 0#8)).foldl copy old = old := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ,List.foldl_cons]
      exact ih
  have align (ops tail : List (Nat × (BitVec 64 → BitVec 8))) (le : ops.length ≤ limit)
      (n : Nat) (old : BitVec 64 → BitVec 8) :
      ((pad ops ++ tail).take n).foldl copy old =
        (tail.take (n-limit)).foldl copy ((ops.take n).foldl copy old) := by
    have len : (pad ops).length = limit := by
      unfold pad
      rw [List.length_append,List.length_replicate]
      omega
    rw [List.take_append,List.foldl_append,len]
    unfold pad
    rw [List.take_append,List.foldl_append,List.take_replicate,zeros]
  have ll : l.length ≤ limit := Nat.le_max_left _ _
  have rr : r.length ≤ limit := Nat.le_max_right _ _
  have iffAligned : pass (pad l ++ a) (pad r ++ b) ↔ pass l r ∧
      ∀ n old, (a.take n).foldl copy (l.foldl copy old) =
        (b.take n).foldl copy (r.foldl copy old) := by
    rw [show pass (pad l ++ a) (pad r ++ b) ↔ _ from law (pad l ++ a) (pad r ++ b)]
    constructor
    · intro h
      constructor
      · unfold pass
        apply (law l r).mpr
        intro n old
        have eq := h (min n limit) old
        rw [align l a ll,align r b rr,Nat.sub_eq_zero_of_le (Nat.min_le_right _ _),
          List.take_zero,List.take_zero,List.foldl_nil,List.foldl_nil,
          ← List.take_take,← List.take_take,List.take_of_length_le ll,List.take_of_length_le rr] at eq
        exact eq
      · intro n old
        have eq := h (limit+n) old
        rw [align l a ll,align r b rr,Nat.add_sub_cancel_left,
          List.take_of_length_le (by omega : l.length ≤ limit+n),
          List.take_of_length_le (by omega : r.length ≤ limit+n)] at eq
        exact eq
    · rintro ⟨first,second⟩ n old
      rw [align l a ll,align r b rr]
      by_cases le : n ≤ limit
      · rw [Nat.sub_eq_zero_of_le le,List.take_zero,List.take_zero,List.foldl_nil,List.foldl_nil]
        exact (law l r).mp first n old
      rw [List.take_of_length_le (by omega : l.length ≤ n),
        List.take_of_length_le (by omega : r.length ≤ n)]
      exact second _ old
  refine ⟨iffAligned,fun first second => iffAligned.mpr ⟨first,?_⟩⟩
  intro n old
  have eq := (law l r).mp first limit old
  rw [List.take_of_length_le ll,List.take_of_length_le rr] at eq
  rw [eq]
  exact (law a b).mp second n _
end IsaWitness.Chip.GB10
end
