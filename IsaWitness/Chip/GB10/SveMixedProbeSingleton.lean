/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveMixedRetryStepIff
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
theorem gb10_sve_mixed_probe_singleton {real : Type} [SailReal real]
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
        ∀ i (hi : i < ys.length), addr ys[i] ∈ xs.map addr ++ [va] →
          let accesses := ys.map fun q => (q.2.2,addr q,q.2.1)
          let bytes := accesses.flatMap fun a =>
            (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
          let obs := fun mem : BitVec 64 → BitVec 8 => (xs.map addr ++ [va]).map fun x => (x,mem x)
          let changed := fun (a b : BitVec 64 → BitVec 8) =>
            let copy := fun (k : Nat) (x : BitVec 64) => if (true,x) ∈ bytes.take k then b x else a x
            (List.range ys.length).filter fun i => decide (obs (copy (i+1)) ≠ obs (copy i))
          ∃ new : BitVec 64 → BitVec 8, changed (fun _ => 0#8) new = [i] ∧
            new (addr ys[i]) = 1#8 ∧ ∀ x, x ≠ addr ys[i] → new x = 0#8) := by
  intro above above₂ isLoad isStore xs ys addr px py
  obtain ⟨va,vb,u,z,v,t,d,e,byte,ld,st,window⟩ :=
    gb10_sve_mixed_retry_step_iff H matched host wb aligned view p hp hit ok
      H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above above₂ isLoad isStore px py
  refine ⟨va,vb,u,z,v,t,d,e,byte,ld,st,?_⟩
  intro i hi hx accesses bytes obs changed
  let old := fun _ : BitVec 64 => 0#8
  let new := fun x : BitVec 64 => if x = addr ys[i] then 1#8 else 0#8
  refine ⟨new,?_,by simp [new],fun x h => by simp [new,h]⟩
  have order : ys.Pairwise (fun x y =>
      0 < (addr y - addr x).toNat ∧ (addr y - addr x).toNat ≤ 15) :=
    gb10_sve_trace_distance H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂
  have inj (j k : Nat) (hj : j < ys.length) (hk : k < ys.length) (lt : j < k) :
      addr ys[j] ≠ addr ys[k] := by
    intro eq
    have pos := (List.pairwise_iff_getElem.mp order j k hj hk lt).1
    rw [eq,BitVec.sub_self] at pos
    contradiction
  have hit : i ∈ changed old new := by
    unfold changed
    rw [List.mem_filter,decide_eq_true_eq]
    refine ⟨List.mem_range.mpr hi,fun eq => ?_⟩
    have h : new (addr ys[i]) = old (addr ys[i]) := (window (BitVec 8) old new i hi).mp eq hx
    simp [old,new] at h
  have onlyHit (j) (h : j ∈ changed old new) : j = i := by
    unfold changed at h
    rw [List.mem_filter,decide_eq_true_eq] at h
    have hj := List.mem_range.mp h.1
    by_cases eq : j = i
    · exact eq
    have ne : addr ys[j] ≠ addr ys[i] := by
      by_cases lt : j < i
      · exact inj j i hj hi lt
      exact (inj i j hi hj (by omega)).symm
    exact False.elim (h.2 ((window (BitVec 8) old new j hj).mpr (fun _ => by change new (addr ys[j]) = old (addr ys[j]); simp [old,new,ne])))
  have nd : (changed old new).Nodup := List.nodup_range.filter _
  change changed old new = [i]
  generalize changed old new = l at hit onlyHit nd ⊢
  cases l with
  | nil => contradiction
  | cons j rest =>
    have eq := onlyHit j List.mem_cons_self
    subst j
    cases rest with
    | nil => rfl
    | cons k tail =>
      have eq := onlyHit k (List.mem_cons_of_mem _ List.mem_cons_self)
      subst k
      exact False.elim ((List.nodup_cons.mp nd).1 List.mem_cons_self)
end IsaWitness.Chip.GB10
end
