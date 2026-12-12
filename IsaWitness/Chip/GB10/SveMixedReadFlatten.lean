/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveMixedPrefixReadCheck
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
theorem gb10_sve_mixed_read_flatten {real : Type} [SailReal real]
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
          let passes := fun seen : List (BitVec 64) =>
            let obs := fun mem : BitVec 64 → BitVec 8 => seen.map fun x => (x,mem x)
            let check := fun steps other : List (Nat × (BitVec 64 → BitVec 8)) =>
              let test := fun b : BitVec 8 => decide (obs (steps.foldl copy (fun _ => b)) = obs (other.foldl copy (fun _ => b)))
              test 0#8 && test 1#8
            (List.range (max l.length r.length)).all (fun i => check (l.take (i+1)) (r.take (i+1)))
          ∀ sets : List (List (BitVec 64)),
            (passes sets.flatten = true ↔ ∀ seen ∈ sets, passes seen = true)) := by
  intro above above₂ isLoad isStore xs ys addr px py
  obtain ⟨va,vb,u,z,v,t,d,e,byte,ld,st,_⟩ :=
    gb10_sve_mixed_prefix_read_check H matched host wb aligned view p hp hit ok
      H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above above₂ isLoad isStore px py
  refine ⟨va,vb,u,z,v,t,d,e,byte,ld,st,?_⟩
  intro l r accesses bytes copy passes sets
  let values := fun (ops : List (Nat × (BitVec 64 → BitVec 8))) (i : Nat) (b : BitVec 8)
      (x : BitVec 64) => (x,(ops.take (i+1)).foldl copy (fun _ => b) x)
  have spec (seen) : passes seen = true ↔
      ∀ i ∈ List.range (max l.length r.length), ∀ x ∈ seen,
        values l i 0#8 x = values r i 0#8 x ∧ values l i 1#8 x = values r i 1#8 x := by
    simp only [passes,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.map_inj_left]
    constructor
    · intro h i hi x hx
      exact ⟨(h i hi).1 x hx,(h i hi).2 x hx⟩
    · intro h i hi
      exact ⟨fun x hx => (h i hi x hx).1,fun x hx => (h i hi x hx).2⟩
  constructor
  · intro flat seen hs
    exact (spec seen).mpr fun i hi x hx =>
      (spec _).mp flat i hi x (List.mem_flatten.mpr ⟨seen,hs,hx⟩)
  · intro allPass
    apply (spec _).mpr
    intro i hi x hx
    obtain ⟨seen,hs,h⟩ := List.mem_flatten.mp hx
    exact (spec seen).mp (allPass seen hs) i hi x h

end IsaWitness.Chip.GB10
end
