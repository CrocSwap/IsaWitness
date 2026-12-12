/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveMixedRetryAligned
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
theorem gb10_sve_mixed_probe_same_fault {real : Type} [SailReal real]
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
    xs.length = 15 → ys.length = 15 →
    ∃ (va vb : BitVec 64) (u z v t : State) (d e : AccessDescriptor) (byte : BitVec 8),
      Mem_read va 1 d u = .error (.User (.Error_ExceptionTaken ())) z ∧
      Mem_set vb 1 e byte v = .error (.User (.Error_ExceptionTaken ())) t ∧
      (va = vb →
        let accesses := ys.map fun q => (q.2.2,addr q,q.2.1)
        let bytes := accesses.flatMap fun a =>
          (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
        let obs := fun (old new : BitVec 64 → BitVec 8) (k : Nat) =>
          (xs.map addr ++ [va]).map fun x => (x,if (true,x) ∈ bytes.take k then new x else old x)
        let changes := fun old new => (List.range ys.length).filter fun k =>
          decide (obs old new (k+1) ≠ obs old new k)
        ∀ old new old₂ new₂, changes old new = changes old₂ new₂ ↔
          ∀ r ∈ xs, (new (addr r) = old (addr r) ↔ new₂ (addr r) = old₂ (addr r))) := by
  intro above above₂ isLoad isStore xs ys addr lx ly
  obtain ⟨va,vb,u,z,v,t,d,e,byte,ld,st,rule⟩ :=
    gb10_sve_mixed_retry_aligned H matched host wb aligned view p hp hit ok
      H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above above₂ isLoad isStore lx ly
  refine ⟨va,vb,u,z,v,t,d,e,byte,ld,st,?_⟩
  intro eq accesses bytes obs changes old new old₂ new₂
  have step (a b) (i) (hi : i < xs.length) :
      obs a b (i+1) ≠ obs a b i ↔ b (addr xs[i]) ≠ a (addr xs[i]) :=
    rule eq (BitVec 8) a b i hi
  have mem (a b) (i) (hi : i < xs.length) :
      i ∈ changes a b ↔ b (addr xs[i]) ≠ a (addr xs[i]) := by
    have h : i < ys.length := by omega
    simp only [changes,List.mem_filter,List.mem_range,h,true_and,decide_eq_true_eq,step a b i hi]
  constructor
  · intro equal r hr
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
    have e := (mem old new i hi).symm.trans
      ((show i ∈ changes old new ↔ i ∈ changes old₂ new₂ by rw [equal]).trans (mem old₂ new₂ i hi))
    exact ⟨fun h => Classical.byContradiction fun ne => e.mpr ne h,
      fun h => Classical.byContradiction fun ne => e.mp ne h⟩
  · intro agree
    apply List.filter_congr
    intro i hi
    have lt : i < xs.length := by
      have := List.mem_range.mp hi
      omega
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,step old new i lt,step old₂ new₂ i lt]
    exact not_congr (agree xs[i] (List.getElem_mem ..))

end IsaWitness.Chip.GB10
end
