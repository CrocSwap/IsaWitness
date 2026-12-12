/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveMixedRetryChanges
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
theorem gb10_sve_mixed_probe_ambiguity {real : Type} [SailReal real]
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
        let zero := fun _ : BitVec 64 => 0#8
          let accesses := ys.map fun q => (q.2.2,addr q,q.2.1)
          let bytes := accesses.flatMap fun a =>
            (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
          let obs := fun mem : BitVec 64 → BitVec 8 => (xs.map addr ++ [va]).map fun x => (x,mem x)
          let changed := fun (a b : BitVec 64 → BitVec 8) =>
            let copy := fun (k : Nat) (x : BitVec 64) => if (true,x) ∈ bytes.take k then b x else a x
            (List.range ys.length).filter fun i => decide (obs (copy (i+1)) ≠ obs (copy i))
          ∀ x ∈ xs.map addr ++ [va], x ∈ ys.map addr →
            ∃ a b : BitVec 64 → BitVec 8, a ≠ b ∧ a x ≠ b x ∧
              changed zero a = changed zero b ∧ changed zero a ≠ []) := by
  intro above above₂ isLoad isStore xs ys addr px py
  obtain ⟨va,vb,u,z,v,t,d,e,byte,ld,st,rule⟩ :=
    gb10_sve_mixed_retry_changes H matched host wb aligned view p hp hit ok
      H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above above₂ isLoad isStore px py
  refine ⟨va,vb,u,z,v,t,d,e,byte,ld,st,?_⟩
  intro zero accesses bytes obs changed x hx covered
  let hits := fun i : Nat =>
    match ys[i]? with
    | none => false
    | some row => decide (addr row ∈ xs.map addr ++ [va])
  have uniform (b : BitVec 8) (nz : b ≠ 0#8) :
      changed zero (fun _ => b) = (List.range ys.length).filter hits := by
    refine Eq.trans (rule zero (fun _ => b)) ?_
    apply List.filter_congr
    intro i hi
    have lt : i < ys.length := List.mem_range.mp hi
    change (match ys[i]? with
      | none => false
      | some row => decide (addr row ∈ xs.map addr ++ [va] ∧ b ≠ 0#8)) = hits i
    simp [hits,List.getElem?_eq_getElem lt,nz]
  refine ⟨(fun _ => 1#8),(fun _ => 2#8),fun eq => ?_,show 1#8 ≠ 2#8 by decide,?_,?_⟩
  · have bad : 1#8 = 2#8 := congrFun eq x
    contradiction
  · exact (uniform 1#8 (by decide)).trans (uniform 2#8 (by decide)).symm
  · obtain ⟨i,hi,eq⟩ := List.getElem_of_mem covered
    rw [List.getElem_map] at eq
    rw [List.length_map] at hi
    have mem : i ∈ (List.range ys.length).filter hits := by
      refine List.mem_filter.mpr ⟨List.mem_range.mpr hi,?_⟩
      unfold hits
      rw [List.getElem?_eq_getElem hi]
      exact decide_eq_true (eq.symm ▸ hx)
    rw [uniform 1#8 (by decide)]
    exact List.ne_nil_of_mem mem

end IsaWitness.Chip.GB10
end
