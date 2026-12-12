/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveMixedMax
public import IsaWitness.Chip.GB10.SveStorePrefixMem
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
theorem gb10_sve_mixed_retry_aligned {real : Type} [SailReal real]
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
      (va = vb → ∀ (α : Type) (old new : BitVec 64 → α) (m : Nat) (hm : m < xs.length),
        let accesses := ys.map fun q => (q.2.2,addr q,q.2.1)
        let bytes := accesses.flatMap fun a =>
          (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
        let copy := fun (k : Nat) (x : BitVec 64) => if (true,x) ∈ bytes.take k then new x else old x
        let obs := fun k => (xs.map addr ++ [va]).map fun x => (x,copy k x)
        (obs (m+1) ≠ obs m ↔ new (addr xs[m]) ≠ old (addr xs[m]))) := by
  intro above above₂ isLoad isStore xs ys addr lx ly
  obtain ⟨va,vb,u,z,v,t,d,e,byte,ld,st,same⟩ :=
    gb10_sve_mixed_max H matched host wb aligned view p hp hit ok
      H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above above₂ isLoad isStore lx ly
  refine ⟨va,vb,u,z,v,t,d,e,byte,ld,st,?_⟩
  intro eq α old new m hm accesses bytes copy obs
  have maps : xs.map addr = ys.map addr := same.mp eq
  have point (k) (x) : copy k x = if x ∈ (xs.take k).map addr then new x else old x := by
    have mem : (true,x) ∈ bytes.take k ↔ x ∈ (ys.take k).map addr :=
      (gb10_sve_store_prefix_mem H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂
        isStore (fun a => BitVec.ofNat 64 (a.getD 0)) old new k x).1
    simp only [copy,mem,List.map_take,maps]
  have order : xs.Pairwise (fun x y =>
      0 < (addr y - addr x).toNat ∧ (addr y - addr x).toNat ≤ 15) :=
    gb10_sve_trace_distance H matched host wb aligned view p hp hit ok
  have cut := order.sublist (List.take_sublist (i := m+1) ..)
  have next := List.take_succ_eq_append_getElem hm
  rw [next] at cut
  have fresh : addr xs[m] ∉ (xs.take m).map addr := by
    intro mem
    obtain ⟨q,hq,e⟩ := List.mem_map.mp mem
    have lt := ((List.pairwise_append.mp cut).2.2 q hq xs[m] List.mem_cons_self).1
    rw [e,BitVec.sub_self] at lt
    contradiction

  have update (x : BitVec 64) : copy (m+1) x =
      if x = addr xs[m] then new x else copy m x := by
    rw [point,point,next,List.map_append]
    simp only [List.mem_append,List.map_singleton,List.mem_singleton]
    by_cases h : x = addr xs[m]
    · rw [ite_eq_left (Or.inr h),ite_eq_left h]
    · rw [ite_eq_right h]
      simp only [h,or_false]
  have atNext : copy (m+1) (addr xs[m]) = new (addr xs[m]) := by
    rw [update,ite_eq_left rfl]
  have before : copy m (addr xs[m]) = old (addr xs[m]) := by
    rw [point,ite_eq_right fresh]
  apply not_congr
  unfold obs
  rw [List.map_inj_left]
  constructor
  · intro all
    have hitAt : addr xs[m] ∈ xs.map addr ++ [va] :=
      List.mem_append_left _ (List.mem_map_of_mem (List.getElem_mem ..))
    have h : copy (m+1) (addr xs[m]) = copy m (addr xs[m]) := congrArg Prod.snd (all _ hitAt)
    rw [atNext,before] at h
    exact h
  · intro equal x _
    apply congrArg (Prod.mk x)
    by_cases ex : x = addr xs[m]
    · subst x; exact atNext.trans (equal.trans before.symm)
    · rw [update,ite_eq_right ex]

end IsaWitness.Chip.GB10
end
