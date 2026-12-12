/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveMixedReadUnionIff
public import IsaWitness.Chip.GB10.SveTraceDistance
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
theorem gb10_sve_mixed_read_waste {real : Type} [SailReal real]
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
          let first := xs.map addr ++ [va]
          let second := zs.map addr ++ [vc]
          (
          ∀ l r,
          passes l r first = true → passes l r second = true →
          ∀ n old, (l.take n).foldl copy old = (r.take n).foldl copy old) →
          ys.length + ((first ++ second).filter fun x => decide (x ∉ ys.map addr)).length ≤
            xs.length + zs.length + 2) := by
  intro above above₂ isLoad isStore above₃ isLoad₃ zs xs ys addr pz px py
  obtain ⟨va,vb,vc,u,z,v,t,u₃,z₃,d,e,d₃,byte,ld,ld₃,st,law⟩ :=
    gb10_sve_mixed_read_union_iff H matched host wb aligned view p hp hit ok
      H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂
      H₃ matched₃ host₃ wb₃ aligned₃ view₃ p₃ hp₃ hit₃ ok₃ above above₂ isLoad isStore above₃ isLoad₃ pz px py
  refine ⟨va,vb,vc,u,z,v,t,u₃,z₃,d,e,d₃,byte,ld,ld₃,st,?_⟩
  intro accesses bytes copy passes first second full
  have nd : (ys.map addr).Nodup := by
    apply List.pairwise_map.mpr
    apply (gb10_sve_trace_distance H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂).imp
    intro x y h eq
    have pos : 0 < (addr y - addr x).toNat := h.1
    rw [eq,BitVec.sub_self] at pos
    exact Nat.lt_irrefl 0 pos
  have sub : ys.map addr ⊆ (first ++ second).filter (fun x => decide (x ∈ ys.map addr)) := by
    intro x hx
    exact List.mem_filter.mpr ⟨law.mpr full hx,decide_eq_true hx⟩
  have bound := nd.length_le_of_subset sub
  rw [List.length_map] at bound
  have partition (addrs : List (BitVec 64)) :
      (addrs.filter fun x => decide (x ∈ ys.map addr)).length +
      (addrs.filter fun x => decide (x ∉ ys.map addr)).length = addrs.length := by
    simpa only [List.countP_eq_length_filter,decide_eq_true_eq] using
      (List.length_eq_countP_add_countP (l := addrs) (fun x => decide (x ∈ ys.map addr))).symm
  apply Nat.le_trans (Nat.add_le_add_right bound _)
  rw [partition]
  simp only [first,second,List.length_map,List.length_append,List.length_cons,List.length_nil]
  omega

end IsaWitness.Chip.GB10
end
