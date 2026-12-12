/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveMixedSummaryBases
public import IsaWitness.Chip.GB10.SveTraceDistance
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
theorem gb10_sve_mixed_summary_necessary {real : Type} [SailReal real]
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
        ∀ (α : Type) (left right : BitVec 64 → α) (witness : α → α),
          let accesses := ys.map fun q => (q.2.2,addr q,q.2.1)
          let bytes := accesses.flatMap fun a =>
            (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
          let copy := fun (mem : BitVec 64 → α) (op : Nat × (BitVec 64 → α)) (x : BitVec 64) =>
            if (true,x) ∈ bytes.take op.1 then op.2 x else mem x
          (∀ x, witness x ≠ x) →
          (∀ i, copy left (i,left) = copy left (i+1,left) →
            copy right (i,left) = copy right (i+1,left) →
            ∀ old, copy old (i,left) = copy old (i+1,left)) →
          ∀ x ∈ ys.map addr, left x ≠ right x) := by
  intro above above₂ isLoad isStore xs ys addr px py
  obtain ⟨va,vb,u,z,v,t,d,e,byte,ld,st,law⟩ :=
    gb10_sve_mixed_summary_bases H matched host wb aligned view p hp hit ok
      H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above above₂ isLoad isStore px py
  refine ⟨va,vb,u,z,v,t,d,e,byte,ld,st,?_⟩
  intro α left right witness accesses bytes copy differs complete x hx eq
  obtain ⟨i,hi,e⟩ := List.getElem_of_mem hx
  rw [List.length_map] at hi
  rw [List.getElem_map] at e
  subst x
  have rule (base : BitVec 64 → α) (k : Nat) (y : BitVec 64) :
      (y ∈ (ys.take k).map addr → copy base (k,left) y = left y) ∧
      (y ∉ (ys.take k).map addr → copy base (k,left) y = base y) :=
    (gb10_sve_store_prefix_mem H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂
      isStore (fun t => BitVec.ofNat 64 (t.getD 0)) base left k y).2
  have next := List.take_succ_eq_append_getElem hi
  have pass (base : BitVec 64 → α) (same : left (addr ys[i]) = base (addr ys[i])) :
      copy base (i,left) = copy base (i+1,left) := by
    funext y
    by_cases early : y ∈ (ys.take i).map addr
    · have late : y ∈ (ys.take (i+1)).map addr := by
        rw [next,List.map_append]
        exact List.mem_append_left _ early
      exact ((rule base i y).1 early).trans ((rule base (i+1) y).1 late).symm
    rw [(rule base i y).2 early]
    by_cases late : y ∈ (ys.take (i+1)).map addr
    · rw [(rule base (i+1) y).1 late]
      rw [next,List.map_append] at late
      rw [List.mem_singleton.mp ((List.mem_append.mp late).resolve_left early)]
      exact same.symm
    exact ((rule base (i+1) y).2 late).symm
  have absent : addr ys[i] ∉ (ys.take i).map addr := by
    intro h
    obtain ⟨r,hr,er⟩ := List.mem_map.mp h
    have trace : ys.Pairwise (fun x y =>
        0 < (addr y - addr x).toNat ∧ (addr y - addr x).toNat ≤ 15) :=
      gb10_sve_trace_distance H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂
    have split := trace.sublist (List.take_sublist (i+1) ys)
    rw [next] at split
    have lt := ((List.pairwise_append.mp split).2.2 r hr ys[i] List.mem_cons_self).1
    rw [er,BitVec.sub_self] at lt
    contradiction
  have present : addr ys[i] ∈ (ys.take (i+1)).map addr := by
    rw [next,List.map_append]
    exact List.mem_append_right _ List.mem_cons_self
  let alt := fun y => witness (left y)
  have conflict := congrFun (complete i (pass left rfl) (pass right eq) alt) (addr ys[i])
  rw [(rule alt i _).2 absent,(rule alt (i+1) _).1 present] at conflict
  exact differs _ conflict

end IsaWitness.Chip.GB10
end
