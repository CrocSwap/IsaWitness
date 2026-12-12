/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveMixedRetryProbe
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
theorem gb10_sve_mixed_probe_count {real : Type} [SailReal real]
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
        let old := fun _ : BitVec 64 => 0#8
        let new := fun _ : BitVec 64 => 1#8
          let accesses := ys.map fun q => (q.2.2,addr q,q.2.1)
          let bytes := accesses.flatMap fun a =>
            (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
          let copy := fun (k : Nat) (x : BitVec 64) => if (true,x) ∈ bytes.take k then new x else old x
          let obs := fun mem : BitVec 64 → BitVec 8 => (xs.map addr ++ [va]).map fun x => (x,mem x)
          let changed := (List.range ys.length).filter fun i =>
            decide (obs (copy (i+1)) ≠ obs (copy i))
          changed.length = ((ys.map addr).filter fun x => decide (x ∈ xs.map addr ++ [va])).length) := by
  intro above above₂ isLoad isStore xs ys addr px py
  obtain ⟨va,vb,u,z,v,t,d,e,byte,ld,st,rule⟩ :=
    gb10_sve_mixed_retry_probe H matched host wb aligned view p hp hit ok
      H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above above₂ isLoad isStore px py
  refine ⟨va,vb,u,z,v,t,d,e,byte,ld,st,?_⟩
  intro old new accesses bytes copy obs changed
  let f := fun i : Nat => if h : i < ys.length then addr ys[i] else va
  let observed := fun x => decide (x ∈ xs.map addr ++ [va])
  have mapped : (List.range ys.length).map f = ys.map addr := by
    apply List.ext_getElem
    · simp
    intro i hi hj
    have lt : i < ys.length := by simpa using hj
    simp [f,lt]
  have probe : changed = (List.range ys.length).filter (fun i => observed (f i)) := by
    unfold changed
    apply List.filter_congr
    intro i hi
    have lt : i < ys.length := List.mem_range.mp hi
    have criterion : obs (copy (i+1)) ≠ obs (copy i) ↔ addr ys[i] ∈ xs.map addr ++ [va] :=
      rule i lt
    simp only [criterion,observed,f,dite_eq_left lt]
  have count (indices : List Nat) :
      (indices.filter fun i => observed (f i)).length = ((indices.map f).filter observed).length := by
    induction indices with
    | nil => rfl
    | cons i rest ih => cases h : observed (f i) <;> simp [h,ih]
  rw [probe, count, mapped]

end IsaWitness.Chip.GB10
end
