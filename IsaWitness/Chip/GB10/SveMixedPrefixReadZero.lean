/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveMixedPrefixReadCheck
public import IsaWitness.Chip.GB10.SveMixedPrefixCheck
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
theorem gb10_sve_mixed_prefix_read_zero {real : Type} [SailReal real]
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
        ∀ (l r : List (Nat × (BitVec 64 → BitVec 8))),
          let accesses := ys.map fun q => (q.2.2,addr q,q.2.1)
          let bytes := accesses.flatMap fun a =>
            (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
          let copy := fun (mem : BitVec 64 → BitVec 8) (op : Nat × (BitVec 64 → BitVec 8)) (x : BitVec 64) =>
            if (true,x) ∈ bytes.take op.1 then op.2 x else mem x
          let obs := fun mem : BitVec 64 → BitVec 8 => (xs.map addr ++ [va]).map fun x => (x,mem x)
          let check := fun steps other : List (Nat × (BitVec 64 → BitVec 8)) =>
            let test := fun b : BitVec 8 => decide (obs (steps.foldl copy (fun _ => b)) = obs (other.foldl copy (fun _ => b)))
            test 0#8 && test 1#8
          let passes := fun a b : List (Nat × (BitVec 64 → BitVec 8)) =>
            (List.range (max a.length b.length)).all fun i => check (a.take (i+1)) (b.take (i+1))
          let zero := fun op : Nat × (BitVec 64 → BitVec 8) =>
            (op.1,fun x => if x ∈ xs.map addr ++ [va] then op.2 x else 0#8)
          let covered := fun (ops : List (Nat × (BitVec 64 → BitVec 8))) x =>
            ops.any fun op => decide ((true,x) ∈ bytes.take op.1)
          let full := fun a b : List (Nat × (BitVec 64 → BitVec 8)) =>
            let test := fun k (bit : BitVec 8) => ys.map fun row =>
              ((a.take k).foldl copy (fun _ => bit) (addr row),(b.take k).foldl copy (fun _ => bit) (addr row))
            (List.range (max a.length b.length)).all fun i =>
              (test (i+1) 0#8 ++ test (i+1) 1#8).all fun pair => pair.1 == pair.2
          (∀ n x, covered (l.take n) x = covered (r.take n) x) →
          (passes l r = true ↔ full (l.map zero) (r.map zero) = true)) := by
  intro above above₂ isLoad isStore xs ys addr px py
  obtain ⟨va,vb,u,z,v,t,d,e,byte,ld,st,law⟩ :=
    gb10_sve_mixed_prefix_read_check H matched host wb aligned view p hp hit ok
      H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above above₂ isLoad isStore px py
  refine ⟨va,vb,u,z,v,t,d,e,byte,ld,st,?_⟩
  intro l r accesses bytes copy obs check passes zero covered full coverage
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,globalLaw⟩ :=
    gb10_sve_mixed_prefix_check H matched host wb aligned view p hp hit ok
      H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above above₂ isLoad isStore px py
  have point (ops : List (Nat × (BitVec 64 → BitVec 8))) (old : BitVec 64 → BitVec 8) (x) :
      (ops.map zero).foldl copy old x = if x ∈ xs.map addr ++ [va] then ops.foldl copy old x
        else if covered ops x then 0#8 else old x := by
    have general (qs : List (Nat × (BitVec 64 → BitVec 8))) (a b : BitVec 64 → BitVec 8)
        (eq : x ∈ xs.map addr ++ [va] → a x = b x) :
        (qs.map zero).foldl copy a x = if x ∈ xs.map addr ++ [va] then qs.foldl copy b x
          else if covered qs x then 0#8 else a x := by
      induction qs generalizing a b with
      | nil =>
        by_cases h : x ∈ xs.map addr ++ [va]
        · exact (eq h).trans (ite_eq_left h).symm
        · simp [covered,h]
      | cons op qs ih =>
        rw [List.map_cons,List.foldl_cons,List.foldl_cons,ih (copy a (zero op)) (copy b op) (by
          intro h; simp only [copy,zero,ite_eq_left h,eq h])]
        by_cases h : x ∈ xs.map addr ++ [va]
        · simp only [ite_eq_left h]
        · rw [ite_eq_right h,ite_eq_right h]
          have c : covered (op :: qs) x = (decide ((true,x) ∈ bytes.take op.1) || covered qs x) := rfl
          rw [c]
          by_cases m : (true,x) ∈ bytes.take op.1
          · rw [decide_eq_true m]; simp [copy,zero,h,m]
          · rw [decide_eq_false m]; simp [copy,zero,m]
    exact general ops old old (fun _ => rfl)
  have readEq : passes l r = true ↔ ∀ n old,
      obs ((l.take n).foldl copy old) = obs ((r.take n).foldl copy old) := law l r
  have fullEq : full (l.map zero) (r.map zero) = true ↔ ∀ n old,
      ((l.map zero).take n).foldl copy old = ((r.map zero).take n).foldl copy old :=
    globalLaw _ _
  rw [readEq,fullEq]
  constructor
  · intro equal n old
    funext x
    rw [← List.map_take,← List.map_take,point,point,coverage n x]
    by_cases h : x ∈ xs.map addr ++ [va]
    · rw [ite_eq_left h,ite_eq_left h]
      exact congrArg Prod.snd (List.map_inj_left.mp (equal n old) x h)
    · rw [ite_eq_right h,ite_eq_right h]
  · intro equal n old
    apply List.map_congr_left
    intro x hx
    have eq := congrFun (equal n old) x
    rw [← List.map_take,← List.map_take,point,point,ite_eq_left hx,ite_eq_left hx] at eq
    exact congrArg (Prod.mk x) eq

end IsaWitness.Chip.GB10
end
