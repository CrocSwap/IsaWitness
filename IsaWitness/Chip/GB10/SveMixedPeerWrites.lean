/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveMixedPeerSteps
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
theorem gb10_sve_mixed_peer_writes {real : Type} [SailReal real]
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
          let limit := max l.length r.length
          let step := fun (ops : List (Nat × (BitVec 64 → BitVec 8))) i =>
            (ops.drop i).headD (0,fun _ => 0#8)
          ((List.range limit).all (fun i => check ((l.drop i).take 1) ((r.drop i).take 1)) = true ↔
            ∀ n, ∀ x ∈ xs.map addr ++ [va],
              ((true,x) ∈ bytes.take (step l n).1 ↔ (true,x) ∈ bytes.take (step r n).1) ∧
              ((true,x) ∈ bytes.take (step l n).1 → (step l n).2 x = (step r n).2 x))) := by
  intro above above₂ isLoad isStore xs ys addr px py
  obtain ⟨va,vb,u,z,v,t,d,e,byte,ld,st,law⟩ :=
    gb10_sve_mixed_peer_steps H matched host wb aligned view p hp hit ok
      H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above above₂ isLoad isStore px py
  refine ⟨va,vb,u,z,v,t,d,e,byte,ld,st,?_⟩
  intro l r accesses bytes copy obs check limit step
  have single (ops : List (Nat × (BitVec 64 → BitVec 8))) (n : Nat) old :
      ((ops.drop n).take 1).foldl copy old = copy old (step ops n) := by
    unfold step
    cases ops.drop n with
    | nil => funext x; simp [copy]
    | cons => rfl
  have criterion : (List.range limit).all
      (fun i => check ((l.drop i).take 1) ((r.drop i).take 1)) = true ↔
      ∀ n old, obs (((l.drop n).take 1).foldl copy old) =
        obs (((r.drop n).take 1).foldl copy old) := law l r
  refine criterion.trans ?_
  simp only [single]
  constructor
  · intro same n x seen
    have eq (b : BitVec 8) : copy (fun _ => b) (step l n) x = copy (fun _ => b) (step r n) x :=
      congrArg Prod.snd (List.map_inj_left.mp (same n (fun _ => b)) x seen)
    have zero := eq 0#8
    have one := eq 1#8
    by_cases a : (true,x) ∈ bytes.take (step l n).1 <;>
      by_cases b : (true,x) ∈ bytes.take (step r n).1 <;>
      simp [copy,a,b] at zero one ⊢
    · exact zero
    · exact False.elim ((by decide : 0#8 ≠ 1#8) (zero.symm.trans one))
    · exact False.elim ((by decide : 0#8 ≠ 1#8) (zero.trans one.symm))
  · intro same n old
    apply List.map_inj_left.mpr
    intro x seen
    obtain ⟨cov,val⟩ := same n x seen
    by_cases a : (true,x) ∈ bytes.take (step l n).1
    · simp [copy,a,cov.mp a,val a]
    · simp [copy,a,mt cov.mpr a]

end IsaWitness.Chip.GB10
end
