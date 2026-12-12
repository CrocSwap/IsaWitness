/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveMixedPrefixReadCheck
public import IsaWitness.Chip.GB10.SveStorePrefixMem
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
theorem gb10_sve_mixed_read_union_hidden {real : Type} [SailReal real]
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
        ∀ x ∈ ys.map addr, x ∉ (xs.map addr ++ [va]) ++ (zs.map addr ++ [vc]) →
          let zero := fun _ : BitVec 64 => 0#8
          let edit := fun y : BitVec 64 => if y = x then 1#8 else 0#8
          let l := [(ys.length,zero)]
          let r := [(ys.length,edit)]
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
          passes first = true ∧ passes second = true ∧
          (∀ seen : List (BitVec 64), x ∉ seen → ∀ n old,
            let obs := fun mem : BitVec 64 → BitVec 8 => seen.map fun y => (y,mem y)
            obs ((l.take n).foldl copy old) = obs ((r.take n).foldl copy old)) ∧
          ∀ old, l.foldl copy old x ≠ r.foldl copy old x) := by
  intro above above₂ isLoad isStore above₃ isLoad₃ zs xs ys addr pz px py
  obtain ⟨va,vb,u,z,v,t,d,e,byte,ld,st,a⟩ :=
    gb10_sve_mixed_prefix_read_check H matched host wb aligned view p hp hit ok
      H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above above₂ isLoad isStore px py
  obtain ⟨vc,_,u₃,z₃,_,_,d₃,_,_,ld₃,_,b⟩ :=
    gb10_sve_mixed_prefix_read_check H₃ matched₃ host₃ wb₃ aligned₃ view₃ p₃ hp₃ hit₃ ok₃
      H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above₃ above₂ isLoad₃ isStore pz py
  refine ⟨va,vb,vc,u,z,v,t,u₃,z₃,d,e,d₃,byte,ld,ld₃,st,?_⟩
  intro x covered hidden zero edit l r accesses bytes copy passes first second
  have same (seen : List (BitVec 64)) (no : x ∉ seen) (n : Nat) (old : BitVec 64 → BitVec 8) :
      let obs := fun mem : BitVec 64 → BitVec 8 => seen.map fun y => (y,mem y)
      obs ((l.take n).foldl copy old) = obs ((r.take n).foldl copy old) := by
    intro obs
    cases n with
    | zero => rfl
    | succ k =>
      simp only [l,r,List.take_succ_cons,List.take_nil,List.foldl_nil,List.foldl_cons]
      apply List.map_congr_left
      intro y hy
      have ne : y ≠ x := fun e => no (e ▸ hy)
      simp only [copy,edit,zero,ite_eq_right ne]
  refine ⟨(a l r).mpr (same first (fun h => hidden (List.mem_append_left _ h))),
    (b l r).mpr (same second (fun h => hidden (List.mem_append_right _ h))),same,?_⟩
  intro old
  have touch : (true,x) ∈ bytes.take ys.length :=
    (gb10_sve_store_prefix_mem H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂
      isStore (fun t => BitVec.ofNat 64 (t.getD 0)) old edit ys.length x).1.mpr
        (by change x ∈ (ys.take ys.length).map addr; rw [List.take_length]; exact covered)
  simp [l,r,copy,touch,edit,zero]
end IsaWitness.Chip.GB10
end
