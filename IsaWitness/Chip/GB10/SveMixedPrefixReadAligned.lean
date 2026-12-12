/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveMixedMax
public import IsaWitness.Chip.GB10.SveMixedSequenceExt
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
theorem gb10_sve_mixed_prefix_read_aligned {real : Type} [SailReal real]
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
          let memoryCheck := fun steps other : List (Nat × (BitVec 64 → BitVec 8)) =>
            let test := fun b : BitVec 8 => ys.map fun row =>
              (steps.foldl copy (fun _ => b) (addr row),other.foldl copy (fun _ => b) (addr row))
            ((test 0#8 ++ test 1#8).all fun pair => pair.1 == pair.2)
          let limit := max l.length r.length
          va = vb →
          (List.range limit).all (fun i => check (l.take (i+1)) (r.take (i+1))) =
            (List.range limit).all (fun i => memoryCheck (l.take (i+1)) (r.take (i+1)))) := by
  intro above above₂ isLoad isStore xs ys addr lx ly
  obtain ⟨va,vb,u,z,v,t,d,e,byte,ld,st,law⟩ :=
    gb10_sve_mixed_max H matched host wb aligned view p hp hit ok
      H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above above₂ isLoad isStore lx ly
  refine ⟨va,vb,u,z,v,t,d,e,byte,ld,st,?_⟩
  have px : 0 < xs.length := by omega
  have py : 0 < ys.length := by omega
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,compareRows⟩ :=
    gb10_sve_mixed_sequence_ext H matched host wb aligned view p hp hit ok
      H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above above₂ isLoad isStore px py
  intro l r accesses bytes copy obs check memoryCheck limit eq
  have rows : xs.map addr = ys.map addr := law.mp eq
  apply congrArg (fun pred => (List.range limit).all pred)
  funext i
  let a := l.take (i+1)
  let b := r.take (i+1)
  let test := fun c : BitVec 8 => ys.map fun row =>
    (a.foldl copy (fun _ => c) (addr row),b.foldl copy (fun _ => c) (addr row))
  have probe (c : BitVec 8) :
      obs (a.foldl copy (fun _ => c)) = obs (b.foldl copy (fun _ => c)) ↔
        ((test c).all fun pair => pair.1 == pair.2) = true := by
    rw [List.all_eq_true]
    constructor
    · intro same pair mem
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp mem
      have seen : addr r ∈ xs.map addr := by rw [rows]; exact List.mem_map_of_mem hr
      exact beq_iff_eq.mpr (congrArg Prod.snd (List.map_inj_left.mp same _ (List.mem_append_left _ seen)))
    · intro all
      apply congrArg obs
      apply (compareRows (BitVec 8) (fun _ => c) a b).mpr
      intro x hx
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
      exact beq_iff_eq.mp (all _ (List.mem_map_of_mem hr))
  apply Bool.eq_iff_iff.mpr
  simp only [check,memoryCheck,List.all_append,Bool.and_eq_true,decide_eq_true_eq]
  exact and_congr (probe 0#8) (probe 1#8)

end IsaWitness.Chip.GB10
end
