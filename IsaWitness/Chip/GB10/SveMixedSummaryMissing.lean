/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveMixedSummaryTest
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Cycle.OutcomeDefs
public import IsaWitness.Chip.GB10.SveTraceDistance
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Leak IsaWitness.Std.Exception.SvcDecode
set_option autoImplicit false
set_option maxRecDepth 16000
theorem gb10_sve_mixed_summary_missing {real : Type} [SailReal real]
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
        ∀ (i : Nat) (hi : i < ys.length),
          let accesses := ys.map fun q => (q.2.2,addr q,q.2.1)
          let bytes := accesses.flatMap fun a =>
            (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
          let copy := fun (mem : BitVec 64 → BitVec 8) (op : Nat × (BitVec 64 → BitVec 8)) (x : BitVec 64) =>
            if (true,x) ∈ bytes.take op.1 then op.2 x else mem x
          ∃ l r : List (Nat × (BitVec 64 → BitVec 8)), ∀ old,
            l.foldl copy old (addr ys[i]) ≠ r.foldl copy old (addr ys[i]) ∧
            (∀ x, x ≠ addr ys[i] → l.foldl copy old x = r.foldl copy old x) ∧
            ∀ j (hj : j < ys.length), j ≠ i →
              l.foldl copy old (addr ys[j]) = r.foldl copy old (addr ys[j])) := by
  intro above above₂ isLoad isStore xs ys addr px py
  obtain ⟨va,vb,u,z,v,t,d,e,byte,ld,st,_⟩ :=
    gb10_sve_mixed_summary_test H matched host wb aligned view p hp hit ok
      H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above above₂ isLoad isStore px py
  refine ⟨va,vb,u,z,v,t,d,e,byte,ld,st,?_⟩
  intro i hi accesses bytes copy
  let zero := fun _ : BitVec 64 => 0#8
  let edit := fun x : BitVec 64 => if x = addr ys[i] then 1#8 else 0#8
  refine ⟨[(ys.length,zero)],[(ys.length,edit)],?_⟩
  intro old
  have covered : (true,addr ys[i]) ∈ bytes.take ys.length := by
    apply (gb10_sve_store_prefix_mem H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂
      isStore (fun key => BitVec.ofNat 64 (key.getD 0)) old edit ys.length (addr ys[i])).1.mpr
    rw [List.take_length]
    exact List.mem_map.mpr ⟨_,List.getElem_mem hi,rfl⟩
  have other (x) (hx : x ≠ addr ys[i]) :
      copy old (ys.length,zero) x = copy old (ys.length,edit) x := by
    simp only [copy,zero,edit,ite_eq_right hx]
  refine ⟨?_,other,?_⟩
  · simp only [List.foldl_cons,List.foldl_nil,copy,ite_eq_left covered,zero,edit,↓reduceIte]
    decide
  · intro j hj diff
    apply other
    have order : ys.Pairwise (fun x y =>
        0 < (addr y - addr x).toNat ∧ (addr y - addr x).toNat ≤ 15) :=
      gb10_sve_trace_distance H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂
    intro eq
    rcases Nat.lt_or_gt_of_ne diff with h | h
    · have pos := (List.pairwise_iff_getElem.mp order j i hj hi h).1
      simp [eq] at pos
    · have pos := (List.pairwise_iff_getElem.mp order i j hi hj h).1
      simp [eq] at pos

end IsaWitness.Chip.GB10
end
