/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveMixedPrefixReadCheck
public import IsaWitness.Chip.GB10.SveMixedSequenceSource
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
theorem gb10_sve_mixed_read_overlap_check {real : Type} [SailReal real]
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
          let overlap := (xs.map addr ++ [va]).filter fun x => decide (x ∈ ys.map addr)
          let check := fun steps other : List (Nat × (BitVec 64 → BitVec 8)) =>
            let test := fun b : BitVec 8 => decide
              (overlap.map (steps.foldl copy (fun _ => b)) = overlap.map (other.foldl copy (fun _ => b)))
            test 0#8 && test 1#8
          let limit := max l.length r.length
          ((List.range limit).all (fun i => check (l.take (i+1)) (r.take (i+1))) = true ↔
            ∀ n old, obs ((l.take n).foldl copy old) = obs ((r.take n).foldl copy old))) := by
  intro above above₂ isLoad isStore xs ys addr px py
  obtain ⟨va,vb,u,z,v,t,d,e,byte,ld,st,law⟩ :=
    gb10_sve_mixed_prefix_read_check H matched host wb aligned view p hp hit ok
      H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above above₂ isLoad isStore px py
  refine ⟨va,vb,u,z,v,t,d,e,byte,ld,st,?_⟩
  intro l r accesses bytes copy obs overlap check limit
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,source⟩ :=
    gb10_sve_mixed_sequence_source H matched host wb aligned view p hp hit ok
      H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above above₂ isLoad isStore px py
  have miss (ops : List (Nat × (BitVec 64 → BitVec 8))) (old : BitVec 64 → BitVec 8)
      (x) (no : x ∉ ys.map addr) : ops.foldl copy old x = old x := by
    apply Classical.byContradiction
    intro diff
    obtain ⟨op,_,mem,_⟩ := source (BitVec 8) old x ops diff
    exact no (((List.take_sublist op.1 ys).map addr).subset mem)
  have same (a b : List (Nat × (BitVec 64 → BitVec 8))) (old : BitVec 64 → BitVec 8) :
      overlap.map (a.foldl copy old) = overlap.map (b.foldl copy old) ↔
        obs (a.foldl copy old) = obs (b.foldl copy old) := by
    unfold obs
    rw [List.map_inj_left,List.map_inj_left]
    constructor
    · intro agree x hx
      apply congrArg (Prod.mk x)
      by_cases mem : x ∈ ys.map addr
      · exact agree x (List.mem_filter.mpr ⟨hx,decide_eq_true mem⟩)
      · exact (miss a old x mem).trans (miss b old x mem).symm
    · intro agree x hx
      exact congrArg Prod.snd (agree x (List.mem_filter.mp hx).1)
  refine Iff.trans ?_ (law l r)
  rw [List.all_eq_true,List.all_eq_true]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro _
  change check (l.take (i+1)) (r.take (i+1)) = true ↔ _
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,same]
  exact Iff.rfl

end IsaWitness.Chip.GB10
end
