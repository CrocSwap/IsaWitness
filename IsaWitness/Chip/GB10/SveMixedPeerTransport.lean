/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveMixedPeerRobust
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
theorem gb10_sve_mixed_peer_transport {real : Type} [SailReal real]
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
        ∀ x ∈ ys.map addr, x ∉ xs.map addr ++ [va] → ∀ y ∈ xs.map addr ++ [va],
          let accesses := ys.map fun q => (q.2.2,addr q,q.2.1)
          let bytes := accesses.flatMap fun a =>
            (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
          let copy := fun (mem : BitVec 64 → BitVec 8) (op : Nat × (BitVec 64 → BitVec 8)) (x : BitVec 64) =>
            if (true,x) ∈ bytes.take op.1 then op.2 x else mem x
          let obs := fun mem : BitVec 64 → BitVec 8 => (xs.map addr ++ [va]).map fun x => (x,mem x)
          let replay := fun (ops : List (Nat × (BitVec 64 → BitVec 8)))
              (peer : Nat → BitVec 64 → BitVec 8 → BitVec 8) (old : BitVec 64 → BitVec 8) (n : Nat) =>
            (List.range n).foldl (fun (mem : BitVec 64 → BitVec 8) i =>
              ((ops.drop i).take 1).foldl copy (fun x => peer i x (mem x))) old
          let transport := fun (mem : BitVec 64 → BitVec 8) z => if z = y then mem x else mem z
          let zero := fun _ : BitVec 64 => 0#8
          let edit := fun z : BitVec 64 => if z = x then 1#8 else 0#8
          let l := [(ys.length,zero)]
          let r := [(ys.length,edit)]
          (∀ peer old n, obs (replay l peer old n) = obs (replay r peer old n)) ∧
          (∀ old, obs (transport (l.foldl copy old)) ≠ obs (transport (r.foldl copy old)))) := by
  intro above above₂ isLoad isStore xs ys addr px py
  obtain ⟨va,vb,u,z,v,t,d,e,byte,ld,st,law⟩ :=
    gb10_sve_mixed_peer_robust H matched host wb aligned view p hp hit ok
      H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above above₂ isLoad isStore px py
  refine ⟨va,vb,u,z,v,t,d,e,byte,ld,st,?_⟩
  intro x written hidden y seen accesses bytes copy obs replay transport zero edit l r
  constructor
  · apply (law l r).mp
    rw [List.all_eq_true]
    intro i hi
    have eq : i = 0 := by simpa [l,r] using hi
    subst i
    have agree (old : BitVec 64 → BitVec 8) :
        obs ((l.drop 0 |>.take 1).foldl copy old) = obs ((r.drop 0 |>.take 1).foldl copy old) := by
      apply List.map_congr_left
      intro z hz
      have ne : z ≠ x := fun e => hidden (e ▸ hz)
      simp only [l,r,List.drop_zero,List.take_succ_cons,List.take_zero,List.foldl_cons,
        List.foldl_nil,copy,edit,zero,ite_eq_right ne]
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨agree _,agree _⟩
  · intro old after
    have h : transport (l.foldl copy old) y = transport (r.foldl copy old) y :=
      congrArg Prod.snd (List.map_inj_left.mp after y seen)
    have covered : (true,x) ∈ bytes.take ys.length := by
      apply (gb10_sve_store_prefix_mem H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂
        isStore (fun key => BitVec.ofNat 64 (key.getD 0)) old edit ys.length x).1.mpr
      rw [List.take_length]
      exact written
    simp only [transport,l,r,List.foldl_cons,List.foldl_nil,copy,zero,edit,
      ite_eq_left covered,↓reduceIte] at h
    contradiction

end IsaWitness.Chip.GB10
end
