/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveMixedSequenceSummary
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
theorem gb10_sve_mixed_summary_length {real : Type} [SailReal real]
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
        ∀ (α : Type) [DecidableEq α] (l r : α) (steps : List (Nat × (BitVec 64 → α))),
          let accesses := ys.map fun q => (q.2.2,addr q,q.2.1)
          let bytes := accesses.flatMap fun a =>
            (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
          let copy := fun (mem : BitVec 64 → α) (op : Nat × (BitVec 64 → α)) (x : BitVec 64) =>
            if (true,x) ∈ bytes.take op.1 then op.2 x else mem x
          let largest := (steps.map Prod.fst).foldr max 0
          let runAt := fun a : α => steps.foldl copy (fun _ => a)
          let hits := ys.filter fun q => decide (runAt l (addr q) = runAt r (addr q))
          l ≠ r → hits = ys.take largest ∧ hits.length = min largest ys.length) := by
  intro above above₂ isLoad isStore xs ys addr px py
  obtain ⟨va,vb,u,z,v,t,d,e,byte,ld,st,law⟩ :=
    gb10_sve_mixed_sequence_summary H matched host wb aligned view p hp hit ok
      H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above above₂ isLoad isStore px py
  refine ⟨va,vb,u,z,v,t,d,e,byte,ld,st,?_⟩
  intro α inst l r steps accesses bytes copy largest runAt hits diff
  obtain ⟨payload,all⟩ := law α (fun _ => l) steps
  let test := fun q => decide (runAt l (addr q) = runAt r (addr q))
  have value (a : α) (x : BitVec 64) :
      runAt a x = if x ∈ (ys.take largest).map addr then payload x else a := by
    have cover : (true,x) ∈ bytes.take largest ↔ x ∈ (ys.take largest).map addr :=
      (gb10_sve_store_prefix_mem H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂
        isStore (fun k => BitVec.ofNat 64 (k.getD 0)) (fun _ => a) payload largest x).1
    have eq : runAt a = copy (fun _ => a) (largest,payload) := all _
    rw [eq]
    simp only [copy,cover]
  have first : (ys.take largest).filter test = ys.take largest := by
    apply List.filter_eq_self.mpr
    intro q hq
    have mem : addr q ∈ (ys.take largest).map addr := List.mem_map_of_mem hq
    exact decide_eq_true (by rw [value,value,ite_eq_left mem,ite_eq_left mem])
  have order : ys.Pairwise (fun x y => 0 < (addr y - addr x).toNat ∧ (addr y - addr x).toNat ≤ 15) :=
    gb10_sve_trace_distance H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂
  rw [← List.take_append_drop largest ys] at order
  have rest : (ys.drop largest).filter test = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro q hq yes
    have miss : addr q ∉ (ys.take largest).map addr := by
      intro mem
      obtain ⟨a,ha,eq⟩ := List.mem_map.mp mem
      have lt := ((List.pairwise_append.mp order).2.2 a ha q hq).1
      rw [eq,BitVec.sub_self] at lt
      contradiction
    have eq : runAt l (addr q) = runAt r (addr q) := of_decide_eq_true yes
    rw [value,value,ite_eq_right miss,ite_eq_right miss] at eq
    exact diff eq
  have eq : hits = ys.take largest :=
    (congrArg (List.filter test) (List.take_append_drop largest ys).symm).trans
      (by rw [List.filter_append,first,rest,List.append_nil])
  exact ⟨eq,by rw [eq,List.length_take]⟩

end IsaWitness.Chip.GB10
end
