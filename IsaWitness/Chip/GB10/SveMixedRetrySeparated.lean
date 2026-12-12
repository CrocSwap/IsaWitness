/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveStoreIndex
public import IsaWitness.Chip.GB10.SveLoadNextVA
public import IsaWitness.Chip.GB10.SveStorePrefixMem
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
theorem gb10_sve_mixed_retry_separated {real : Type} [SailReal real]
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
      (15 ≤ (va - vb).toNat → 15 ≤ (vb - va).toNat →
        ∀ (α : Type) (old new : BitVec 64 → α) (m : Nat),
          let accesses := ys.map fun q => (q.2.2,addr q,q.2.1)
          let bytes := accesses.flatMap fun a =>
            (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
          let copy := fun (k : Nat) (x : BitVec 64) => if (true,x) ∈ bytes.take k then new x else old x
          let obs := fun mem : BitVec 64 → α => (xs.map addr ++ [va]).map fun x => (x,mem x)
          obs (copy (m+1)) ≠ obs (copy m) →
            ∃ h : m < ys.length, m = 0 ∧ addr ys[m] = va ∧
              (vb - va).toNat = 15 ∧ new va ≠ old va) := by
  intro above above₂ isLoad isStore xs ys addr px py
  obtain ⟨va,u,z,d,ld,_,near⟩ := gb10_sve_load_next_va H matched host wb aligned view p hp hit ok above px isLoad
  obtain ⟨vb,v,t,e,byte,st,idx⟩ :=
    gb10_sve_store_index H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above₂ py isStore
  refine ⟨va,vb,u,z,v,t,d,e,byte,ld,st,?_⟩
  intro ab ba α old new m accesses bytes copy obs diff
  have rule (k : Nat) (x : BitVec 64) :
      (x ∈ (ys.take k).map addr → copy k x = new x) ∧
      (x ∉ (ys.take k).map addr → copy k x = old x) :=
    (gb10_sve_store_prefix_mem H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂
      isStore (fun t => BitVec.ofNat 64 (t.getD 0)) old new k x).2
  have change : ∃ x ∈ xs.map addr ++ [va], copy (m+1) x ≠ copy m x := by
    apply Classical.byContradiction
    intro none
    apply diff
    unfold obs
    rw [List.map_inj_left]
    intro x hx
    exact congrArg (Prod.mk x) (Classical.byContradiction (fun ne => none ⟨x,hx,ne⟩))
  obtain ⟨x,hx,ne⟩ := change
  have miss : x ∉ (ys.take m).map addr := by
    intro mem
    have incl : (ys.take m).Sublist (ys.take (m+1)) := by
      rw [← show (ys.take (m+1)).take m = ys.take m by rw [List.take_take,Nat.min_eq_left (by omega)]]
      exact List.take_sublist ..
    exact ne (((rule _ x).1 ((incl.map addr).subset mem)).trans ((rule _ x).1 mem).symm)
  rw [(rule m x).2 miss] at ne
  have mem : x ∈ (ys.take (m+1)).map addr :=
    Classical.byContradiction fun no => ne ((rule _ x).2 no)
  rw [(rule (m+1) x).1 mem] at ne
  have hm : m < ys.length := by
    by_cases h : m < ys.length
    · exact h
    rw [List.take_of_length_le (by omega : ys.length ≤ m)] at miss
    rw [List.take_of_length_le (by omega : ys.length ≤ m+1)] at mem
    contradiction
  rw [List.take_succ_eq_append_getElem hm,List.map_append] at mem
  have eq : x = addr ys[m] := List.mem_singleton.mp ((List.mem_append.mp mem).resolve_left miss)
  have bound : ys.length - m ≤ (vb - addr ys[m]).toNat ∧ (vb - addr ys[m]).toNat + m ≤ 15 := idx m hm
  rw [← eq] at bound
  have pending : x = va := by
    rcases List.mem_append.mp hx with h | h
    · obtain ⟨r,hr,same⟩ := List.mem_map.mp h
      have l : 0 < (va - addr r).toNat ∧ (va - addr r).toNat ≤ 15 := near r hr
      rw [same] at l
      have av := va.isLt
      have bv := vb.isLt
      have xv := x.isLt
      simp only [BitVec.toNat_sub] at ab ba l bound
      omega
    exact List.mem_singleton.mp h
  rw [pending] at ne bound
  exact ⟨hm,by omega,eq.symm.trans pending,by omega,ne⟩
end IsaWitness.Chip.GB10
end
