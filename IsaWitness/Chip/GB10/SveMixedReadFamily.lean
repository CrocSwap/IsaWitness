/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveMixedReadFlatten
public import IsaWitness.Chip.GB10.SveMixedSummaryTest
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
theorem gb10_sve_mixed_read_family {real : Type} [SailReal real]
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
        ∀ sets : List (List (BitVec 64)),
          let accesses := ys.map fun q => (q.2.2,addr q,q.2.1)
          let bytes := accesses.flatMap fun a =>
            (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
          let copy := fun (mem : BitVec 64 → BitVec 8) (op : Nat × (BitVec 64 → BitVec 8)) (x : BitVec 64) =>
            if (true,x) ∈ bytes.take op.1 then op.2 x else mem x
          let passes := fun (l r : List (Nat × (BitVec 64 → BitVec 8))) (seen : List (BitVec 64)) =>
            let obs := fun mem : BitVec 64 → BitVec 8 => seen.map fun x => (x,mem x)
            let check := fun steps other : List (Nat × (BitVec 64 → BitVec 8)) =>
              let test := fun b : BitVec 8 => decide (obs (steps.foldl copy (fun _ => b)) = obs (other.foldl copy (fun _ => b)))
              test 0#8 && test 1#8
            (List.range (max l.length r.length)).all (fun i => check (l.take (i+1)) (r.take (i+1)))
          ((∀ l r, (∀ seen ∈ sets, passes l r seen = true) →
            ∀ n old, (l.take n).foldl copy old = (r.take n).foldl copy old) ↔
              ∀ x ∈ ys.map addr, x ∈ sets.flatten)) := by
  intro above above₂ isLoad isStore xs ys addr px py
  obtain ⟨va,vb,u,z,v,t,d,e,byte,ld,st,flat⟩ :=
    gb10_sve_mixed_read_flatten H matched host wb aligned view p hp hit ok
      H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above above₂ isLoad isStore px py
  refine ⟨va,vb,u,z,v,t,d,e,byte,ld,st,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,compareRows⟩ :=
    gb10_sve_mixed_sequence_ext H matched host wb aligned view p hp hit ok
      H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above above₂ isLoad isStore px py
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,universal⟩ :=
    gb10_sve_mixed_summary_test H matched host wb aligned view p hp hit ok
      H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above above₂ isLoad isStore px py
  intro sets accesses bytes copy passes
  constructor
  · intro complete x written
    apply Classical.byContradiction
    intro hidden
    let zero := fun _ : BitVec 64 => 0#8
    let edit := fun y : BitVec 64 => if y = x then 1#8 else 0#8
    let l := [(ys.length,zero)]
    let r := [(ys.length,edit)]
    have pass : passes l r sets.flatten = true := by
      simp only [passes,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.map_inj_left]
      intro i _
      constructor <;> intro y hy <;>
        have ne : y ≠ x := fun e => hidden (e ▸ hy)
      all_goals simp only [l,r,List.take_succ_cons,List.take_nil,List.foldl_nil,List.foldl_cons,
        copy,edit,zero,ite_eq_right ne]
    have hitByte : (true,x) ∈ bytes.take ys.length := by
      apply (gb10_sve_store_prefix_mem H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂
        isStore (fun key => BitVec.ofNat 64 (key.getD 0)) zero edit ys.length x).1.mpr
      rw [List.take_length]
      exact written
    have bad : copy zero (ys.length,zero) x = copy zero (ys.length,edit) x :=
      congrFun (complete l r ((flat l r sets).mp pass) 1 zero) x
    simp only [copy,zero,edit,ite_eq_left hitByte,↓reduceIte] at bad
    contradiction
  · intro cover l r allPass n old
    have h : passes l r sets.flatten = true := (flat l r sets).mpr allPass
    simp only [passes,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.map_inj_left] at h
    let limit := max l.length r.length
    have atCut (k : Nat) (le : k ≤ limit) :
        (l.take k).foldl copy old = (r.take k).foldl copy old := by
      cases k with
      | zero => rfl
      | succ i =>
        have pair := h i (List.mem_range.mpr le)
        refine (universal (l.take (i+1)) (r.take (i+1))).mpr ?_ old
        exact ⟨(compareRows _ _ _ _).mpr (fun x hx => congrArg Prod.snd (pair.1 x (cover x hx))),
          (compareRows _ _ _ _).mpr (fun x hx => congrArg Prod.snd (pair.2 x (cover x hx)))⟩
    by_cases h : n ≤ limit
    · exact atCut n h
    have last := atCut limit (Nat.le_refl _)
    have left : l.length ≤ limit := Nat.le_max_left _ _
    have right : r.length ≤ limit := Nat.le_max_right _ _
    rw [List.take_of_length_le left,List.take_of_length_le right] at last
    rw [List.take_of_length_le (show l.length ≤ n by omega),
      List.take_of_length_le (show r.length ≤ n by omega)]
    exact last
end IsaWitness.Chip.GB10
end
