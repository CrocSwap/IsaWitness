/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveLoadNextVA
public import IsaWitness.Chip.GB10.SveStoreIndex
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
theorem gb10_sve_mixed_prefix_read_sparse {real : Type} [SailReal real]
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
    0 < xs.length → ∀ (_ : 1 < ys.length),
    ∃ (va vb : BitVec 64) (u z v t : State) (d e : AccessDescriptor) (byte : BitVec 8),
      Mem_read va 1 d u = .error (.User (.Error_ExceptionTaken ())) z ∧
      Mem_set vb 1 e byte v = .error (.User (.Error_ExceptionTaken ())) t ∧
      (
        15 ≤ (va - vb).toNat → 15 ≤ (vb - va).toNat →
          let x := addr ys[1]
          x ∉ xs.map addr ++ [va] ∧
          let accesses := ys.map fun q => (q.2.2,addr q,q.2.1)
          let bytes := accesses.flatMap fun a =>
            (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
          let copy := fun (mem : BitVec 64 → BitVec 8) (op : Nat × (BitVec 64 → BitVec 8)) (x : BitVec 64) =>
            if (true,x) ∈ bytes.take op.1 then op.2 x else mem x
          let obs := fun mem : BitVec 64 → BitVec 8 => (xs.map addr ++ [va]).map fun x => (x,mem x)
          let zero := fun _ : BitVec 64 => 0#8
          let edit := fun y : BitVec 64 => if y = x then 1#8 else 0#8
          let l := [(ys.length,zero)]
          let r := [(ys.length,edit)]
          (∀ n old, obs ((l.take n).foldl copy old) = obs ((r.take n).foldl copy old)) ∧
          ∀ old, l.foldl copy old x = 0#8 ∧ r.foldl copy old x = 1#8 ∧
            l.foldl copy old ≠ r.foldl copy old) := by
  intro above above₂ isLoad isStore xs ys addr px py
  obtain ⟨va,u,z,d,ld,_,near⟩ := gb10_sve_load_next_va H matched host wb aligned view p hp hit ok above px isLoad
  obtain ⟨vb,v,t,e,byte,st,idx⟩ :=
    gb10_sve_store_index H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above₂
      (show 0 < ys.length by omega) isStore
  refine ⟨va,vb,u,z,v,t,d,e,byte,ld,st,?_⟩
  intro ab ba x
  have bound : ys.length - 1 ≤ (vb - x).toNat ∧ (vb - x).toNat + 1 ≤ 15 := idx 1 py
  have hidden : x ∉ xs.map addr ++ [va] := by
    intro mem
    rcases List.mem_append.mp mem with h | h
    · obtain ⟨q,hq,eq⟩ := List.mem_map.mp h
      have read : 0 < (va - addr q).toNat ∧ (va - addr q).toNat ≤ 15 := near q hq
      rw [eq] at read
      have av := va.isLt
      have bv := vb.isLt
      have xv := x.isLt
      simp only [BitVec.toNat_sub] at read bound ab ba
      omega
    rw [List.mem_singleton.mp h] at bound
    omega
  refine ⟨hidden,?_⟩
  intro accesses bytes copy obs zero edit l r
  have covered : x ∈ ys.map addr := List.mem_map.mpr ⟨ys[1],List.getElem_mem py,rfl⟩
  constructor
  · intro n old
    cases n with
    | zero => rfl
    | succ k =>
      change obs ((l.take (k+1)).foldl copy old) = obs ((r.take (k+1)).foldl copy old)
      simp only [l,r,List.take_succ_cons,List.take_nil,List.foldl_nil,List.foldl_cons]
      apply List.map_congr_left
      intro y hy
      have ne : y ≠ x := fun e => hidden (e ▸ hy)
      simp only [copy,edit,zero,ite_eq_right ne]
  · intro old
    have touch : (true,x) ∈ bytes.take ys.length :=
      (gb10_sve_store_prefix_mem H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂
        isStore (fun t => BitVec.ofNat 64 (t.getD 0)) old edit ys.length x).1.mpr
          (by change x ∈ (ys.take ys.length).map addr; rw [List.take_length]; exact covered)
    have left : l.foldl copy old x = 0#8 := by simp [l,copy,touch,zero]
    have right : r.foldl copy old x = 1#8 := by simp [r,copy,touch,edit]
    exact ⟨left,right,fun eq => (by decide : 0#8 ≠ 1#8) (left.symm.trans ((congrFun eq x).trans right))⟩
end IsaWitness.Chip.GB10
end
