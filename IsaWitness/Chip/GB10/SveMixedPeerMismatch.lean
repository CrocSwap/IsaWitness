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
theorem gb10_sve_mixed_peer_mismatch {real : Type} [SailReal real]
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
          let passes := fun a b : List (Nat × (BitVec 64 → BitVec 8)) =>
            (List.range (max a.length b.length)).all (fun i => check (a.take (i+1)) (b.take (i+1)))
          let step := fun (ops : List (Nat × (BitVec 64 → BitVec 8))) (n : Nat) => ops[n]?.toList
          let cut := fun (ops : List (Nat × (BitVec 64 → BitVec 8))) (n : Nat) =>
            (ops[n]?.map Prod.fst).getD 0
          passes l r = true → ∀ n old,
            obs ((step l n).foldl copy old) ≠ obs ((step r n).foldl copy old) →
            ∃ x ∈ xs.map addr ++ [va],
              ¬ (x ∈ (ys.take (cut l n)).map addr ↔ x ∈ (ys.take (cut r n)).map addr)) := by
  intro above above₂ isLoad isStore xs ys addr px py
  obtain ⟨va,vb,u,z,v,t,d,e,byte,ld,st,law⟩ :=
    gb10_sve_mixed_prefix_read_check H matched host wb aligned view p hp hit ok
      H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above above₂ isLoad isStore px py
  refine ⟨va,vb,u,z,v,t,d,e,byte,ld,st,?_⟩
  intro l r accesses bytes copy obs check passes step cut pass n old diff
  apply Classical.byContradiction
  intro no
  apply diff
  unfold obs
  apply List.map_congr_left
  intro x hx
  apply congrArg (Prod.mk x)
  have same : x ∈ (ys.take (cut l n)).map addr ↔ x ∈ (ys.take (cut r n)).map addr :=
    Classical.byContradiction fun h => no ⟨x,hx,h⟩
  have mem (k) : (true,x) ∈ bytes.take k ↔ x ∈ (ys.take k).map addr :=
    (gb10_sve_store_prefix_mem H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂
      isStore (fun key => BitVec.ofNat 64 (key.getD 0)) old old k x).1
  have after : (l.take (n+1)).foldl copy old x = (r.take (n+1)).foldl copy old x :=
    congrArg Prod.snd (List.map_inj_left.mp ((law l r).mp pass (n+1) old) x hx)
  rw [List.take_add_one,List.take_add_one,List.foldl_append,List.foldl_append] at after
  have active (ops) (h : x ∈ (ys.take (cut ops n)).map addr) (base) :
      (step ops n).foldl copy old x = (step ops n).foldl copy base x := by
    have touched := (mem _).mpr h
    unfold step
    unfold cut at touched
    cases e : ops[n]? with
    | none => simp [e] at touched
    | some op =>
      rw [e] at touched
      have hitByte : (true,x) ∈ bytes.take op.1 := touched
      exact (ite_eq_left hitByte : copy old op x = op.2 x).trans
        (ite_eq_left hitByte : copy base op x = op.2 x).symm
  have idle (ops) (h : x ∉ (ys.take (cut ops n)).map addr) :
      (step ops n).foldl copy old x = old x := by
    have miss := mt (mem _).mp h
    unfold step
    unfold cut at miss
    cases e : ops[n]? with
    | none => rfl
    | some op =>
      rw [e] at miss
      exact (ite_eq_right miss : copy old op x = old x)
  by_cases h : x ∈ (ys.take (cut l n)).map addr
  · exact (active l h _).trans (after.trans (active r (same.mp h) _).symm)
  · exact (idle l h).trans (idle r (mt same.mpr h)).symm

end IsaWitness.Chip.GB10
end
