/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveMixedNoAlias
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
theorem gb10_sve_mixed_probe_separated {real : Type} [SailReal real]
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
        ∀ (i : Nat) (hi : i < ys.length),
          let old := fun _ : BitVec 64 => 0#8
          let new := fun _ : BitVec 64 => 1#8
          let accesses := ys.map fun q => (q.2.2,addr q,q.2.1)
          let bytes := accesses.flatMap fun a =>
            (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
          let copy := fun (k : Nat) (x : BitVec 64) => if (true,x) ∈ bytes.take k then new x else old x
          let obs := fun mem : BitVec 64 → BitVec 8 => (xs.map addr ++ [va]).map fun x => (x,mem x)
          addr ys[i] ∉ xs.map addr ∧
          (obs (copy (i+1)) ≠ obs (copy i) ↔ addr ys[i] = va)) := by
  intro above above₂ isLoad isStore xs ys addr px py
  obtain ⟨va,vb,u,z,v,t,d,e,byte,ld,st,apart⟩ :=
    gb10_sve_mixed_no_alias H matched host wb aligned view p hp hit ok
      H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above above₂ isLoad isStore px py
  refine ⟨va,vb,u,z,v,t,d,e,byte,ld,st,?_⟩
  intro ab ba i hi old new accesses bytes copy obs
  have rule (k : Nat) (x : BitVec 64) :
      (x ∈ (ys.take k).map addr → copy k x = new x) ∧
      (x ∉ (ys.take k).map addr → copy k x = old x) :=
    (gb10_sve_store_prefix_mem H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂
      isStore (fun t => BitVec.ofNat 64 (t.getD 0)) old new k x).2
  have missed (x) (hx : x ∈ xs.map addr) (q) (hq : q ∈ ys) : addr q ≠ x := by
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
    exact (apart ab ba r hr q hq).symm
  have absent : addr ys[i] ∉ xs.map addr :=
    fun hx => missed _ hx _ (List.getElem_mem hi) rfl
  refine ⟨absent,?_,?_⟩
  · intro diff
    apply Classical.byContradiction
    intro ne
    apply diff
    unfold obs
    rw [List.map_inj_left]
    intro x hx
    have other : addr ys[i] ≠ x := by
      rcases List.mem_append.mp hx with h | h
      · exact missed _ h _ (List.getElem_mem hi)
      rw [List.mem_singleton.mp h]
      exact ne
    apply congrArg (Prod.mk x)
    have eq : x ∈ (ys.take (i+1)).map addr ↔ x ∈ (ys.take i).map addr := by
      rw [List.take_succ_eq_append_getElem hi,List.map_append]
      simp [Ne.symm other]
    by_cases mem : x ∈ (ys.take i).map addr
    · rw [(rule _ x).1 (eq.mpr mem),(rule _ x).1 mem]
    rw [(rule _ x).2 (fun h => mem (eq.mp h)),(rule _ x).2 mem]
  · intro same agree
    have order : ys.Pairwise (fun x y =>
        0 < (addr y - addr x).toNat ∧ (addr y - addr x).toNat ≤ 15) :=
      gb10_sve_trace_distance H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂
    have split := order.sublist (List.take_sublist (i+1) ys)
    rw [List.take_succ_eq_append_getElem hi] at split
    have before : va ∉ (ys.take i).map addr := by
      intro h
      obtain ⟨r,hr,eq⟩ := List.mem_map.mp h
      have lt := ((List.pairwise_append.mp split).2.2 r hr ys[i] List.mem_cons_self).1
      rw [eq,same,BitVec.sub_self] at lt
      contradiction
    have after : va ∈ (ys.take (i+1)).map addr := by
      rw [List.take_succ_eq_append_getElem hi,List.map_append]
      exact List.mem_append_right _ (List.mem_singleton.mpr same.symm)
    unfold obs at agree
    rw [List.map_inj_left] at agree
    have eq : copy (i+1) va = copy i va := congrArg Prod.snd (agree va (by simp))
    rw [(rule _ va).1 after,(rule _ va).2 before] at eq
    exact (by decide : 1#8 ≠ 0#8) eq
end IsaWitness.Chip.GB10
end
