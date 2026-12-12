/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveMixedReadSupport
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
theorem gb10_sve_mixed_read_cost {real : Type} [SailReal real]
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
          let obs := fun mem : BitVec 64 → BitVec 8 => (xs.map addr ++ [va]).map fun x => (x,mem x)
          let check := fun steps other : List (Nat × (BitVec 64 → BitVec 8)) =>
            let test := fun b : BitVec 8 => decide (obs (steps.foldl copy (fun _ => b)) = obs (other.foldl copy (fun _ => b)))
            test 0#8 && test 1#8
          let passes := fun a b : List (Nat × (BitVec 64 → BitVec 8)) =>
            (List.range (max a.length b.length)).all (fun i => check (a.take (i+1)) (b.take (i+1)))
          ∃ support : List (BitVec 64), support.Nodup ∧
            support.length ≤ xs.length + 1 ∧ support.length ≤ ys.length ∧
            (∀ x, x ∈ support ↔ x ∈ xs.map addr ++ [va] ∧ x ∈ ys.map addr) ∧
            ∀ l r : List (Nat × (BitVec 64 → BitVec 8)),
              let pairs := fun n (b : BitVec 8) => support.map fun x =>
                ((l.take n).foldl copy (fun _ => b) x,(r.take n).foldl copy (fun _ => b) x)
              let comparisons := fun n => pairs n 0#8 ++ pairs n 1#8
              (∀ n, (comparisons n).length = 2 * support.length ∧
                (comparisons n).length ≤ 2 * min ys.length (xs.length+1)) ∧
              (passes l r = true ↔ (List.range (max l.length r.length)).all
                (fun i => (comparisons (i+1)).all fun pair => pair.1 == pair.2) = true)) := by
  intro above above₂ isLoad isStore xs ys addr px py
  obtain ⟨va,vb,u,z,v,t,d,e,byte,ld,st,law⟩ :=
    gb10_sve_mixed_read_support H matched host wb aligned view p hp hit ok
      H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above above₂ isLoad isStore px py
  refine ⟨va,vb,u,z,v,t,d,e,byte,ld,st,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,source⟩ :=
    gb10_sve_mixed_sequence_source H matched host wb aligned view p hp hit ok
      H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above above₂ isLoad isStore px py
  intro accesses bytes copy obs check passes
  obtain ⟨support,nd,hl,hr,mem,agree⟩ := law
  refine ⟨support,nd,hl,hr,mem,?_⟩
  intro l r pairs comparisons
  constructor
  · intro n
    simp only [comparisons,pairs,List.length_append,List.length_map]
    rw [← Nat.two_mul]
    exact ⟨rfl,Nat.mul_le_mul_left 2 (Nat.le_min.mpr ⟨hr,hl⟩)⟩
  · constructor
    · intro passed
      apply List.all_eq_true.mpr
      intro i _
      unfold comparisons
      rw [List.all_append,Bool.and_eq_true]
      have one (b : BitVec 8) : ((pairs (i+1) b).all fun pair => pair.1 == pair.2) = true := by
        apply List.all_eq_true.mpr
        intro pair hp'
        obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp'
        exact beq_iff_eq.mpr ((agree l r).mp passed (i+1) (fun _ => b) x hx)
      exact ⟨one _,one _⟩
    · intro passed
      apply List.all_eq_true.mpr
      intro i hi
      have h := List.all_eq_true.mp passed i hi
      unfold comparisons at h
      rw [List.all_append,Bool.and_eq_true] at h
      have one (b : BitVec 8) (okB : ((pairs (i+1) b).all fun pair => pair.1 == pair.2) = true) :
          obs ((l.take (i+1)).foldl copy (fun _ => b)) = obs ((r.take (i+1)).foldl copy (fun _ => b)) := by
        apply List.map_inj_left.mpr
        intro x seen
        apply congrArg (Prod.mk x)
        by_cases written : x ∈ ys.map addr
        · exact beq_iff_eq.mp (List.all_eq_true.mp okB _
            (List.mem_map_of_mem ((mem x).mpr ⟨seen,written⟩)))
        have idle (ops) : List.foldl copy (fun _ => b) ops x = b := by
          apply Classical.byContradiction
          intro diff
          obtain ⟨op,_,covered,_⟩ := source (BitVec 8) (fun _ => b) x ops diff
          obtain ⟨row,hrow,eq⟩ := List.mem_map.mp covered
          exact written (List.mem_map.mpr ⟨row,List.mem_of_mem_take hrow,eq⟩)
        exact (idle _).trans (idle _).symm
      exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (one _ h.1),decide_eq_true (one _ h.2)⟩

end IsaWitness.Chip.GB10
end
