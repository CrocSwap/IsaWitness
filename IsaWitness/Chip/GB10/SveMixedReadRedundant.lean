/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveMixedReadFlatten
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Cycle.OutcomeDefs
public import IsaWitness.Chip.GB10.SveMixedSequenceSource
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Leak IsaWitness.Std.Exception.SvcDecode
set_option autoImplicit false
set_option maxRecDepth 16000
theorem gb10_sve_mixed_read_redundant {real : Type} [SailReal real]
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
          ∀ (sets : List (List (BitVec 64))) (extra : List (BitVec 64)),
            ((∀ l r, (∀ s ∈ sets, passes s l r = true) → passes extra l r = true) ↔
              ∀ x ∈ extra, x ∈ ys.map addr → x ∈ sets.flatten)) := by
  intro above above₂ isLoad isStore xs ys addr px py
  obtain ⟨va,vb,u,z,v,t,d,e,byte,ld,st,law⟩ :=
    gb10_sve_mixed_read_flatten H matched host wb aligned view p hp hit ok
      H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above above₂ isLoad isStore px py
  refine ⟨va,vb,u,z,v,t,d,e,byte,ld,st,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,source⟩ :=
    gb10_sve_mixed_sequence_source H matched host wb aligned view p hp hit ok
      H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above above₂ isLoad isStore px py
  intro accesses bytes copy passes sets extra
  let values := fun (ops : List (Nat × (BitVec 64 → BitVec 8))) (i : Nat) (b : BitVec 8)
      (x : BitVec 64) => (x,(ops.take (i+1)).foldl copy (fun _ => b) x)
  have spec (seen l r) : passes seen l r = true ↔
      ∀ i ∈ List.range (max l.length r.length), ∀ x ∈ seen,
        values l i 0#8 x = values r i 0#8 x ∧ values l i 1#8 x = values r i 1#8 x := by
    simp only [passes,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.map_inj_left]
    constructor
    · intro h i hi x hx
      exact ⟨(h i hi).1 x hx,(h i hi).2 x hx⟩
    · intro h i hi
      exact ⟨fun x hx => (h i hi x hx).1,fun x hx => (h i hi x hx).2⟩
  constructor
  · intro redundant x hx written
    apply Classical.byContradiction
    intro missing
    let zero := fun _ : BitVec 64 => 0#8
    let edit := fun y : BitVec 64 => if y = x then 1#8 else 0#8
    let l := [(ys.length,zero)]
    let r := [(ys.length,edit)]
    have hitByte : (true,x) ∈ bytes.take ys.length := by
      apply (gb10_sve_store_prefix_mem H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂
        isStore (fun key => BitVec.ofNat 64 (key.getD 0)) zero edit ys.length x).1.mpr
      rw [List.take_length]
      exact written
    have flat : passes sets.flatten l r = true := by
      apply (spec _ _ _).mpr
      intro i _ y hy
      have ne : y ≠ x := fun eq => missing (eq ▸ hy)
      simp only [values,l,r,List.take_succ_cons,List.take_nil,List.foldl_cons,List.foldl_nil,
        copy,edit,zero,ite_eq_right ne,and_self]
    have extraPass := redundant l r ((law l r sets).mp flat)
    have h := ((spec extra l r).mp extraPass 0 (by simp [l,r]) x hx).1
    have bad : copy zero (ys.length,zero) x = copy zero (ys.length,edit) x := congrArg Prod.snd h
    simp only [copy,zero,edit,ite_eq_left hitByte,↓reduceIte] at bad
    contradiction
  · intro covered l r allPass
    have flat := (law l r sets).mpr allPass
    apply (spec _ _ _).mpr
    intro i hi x hx
    by_cases written : x ∈ ys.map addr
    · exact (spec sets.flatten l r).mp flat i hi x (covered x hx written)
    have idle (ops) (b : BitVec 8) : values ops i b x = (x,b) := by
      apply congrArg (Prod.mk x)
      apply Classical.byContradiction
      intro diff
      obtain ⟨op,_,cov,_⟩ := source (BitVec 8) (fun _ => b) x (ops.take (i+1)) diff
      obtain ⟨row,hrow,eq⟩ := List.mem_map.mp cov
      exact written (List.mem_map.mpr ⟨row,List.mem_of_mem_take hrow,eq⟩)
    exact ⟨(idle l _).trans (idle r _).symm,(idle l _).trans (idle r _).symm⟩

end IsaWitness.Chip.GB10
end
