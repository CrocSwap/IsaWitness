/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveLoadIndexBoth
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
theorem gb10_sve_mixed_values_aligned {real : Type} [SailReal real]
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
      (va = vb → ∀ (α : Type) (old new other : BitVec 64 → α),
        let accesses := ys.map fun q => (q.2.2,addr q,q.2.1)
        let bytes := accesses.flatMap fun a =>
          (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
        let copy := fun (v : BitVec 64 → α) (x : BitVec 64) =>
          if (true,x) ∈ bytes.take ys.length then v x else old x
        let obs := fun v => (xs.map addr ++ [va]).map fun x => (x,copy v x)
        va ∉ xs.map addr ∧ copy new va = old va ∧ copy other va = old va ∧
          (obs new = obs other ↔ ∀ x ∈ xs.map addr, new x = other x)) := by
  intro above above₂ isLoad isStore xs ys addr lx ly
  have px : 0 < xs.length := by omega
  have py : 0 < ys.length := by omega
  obtain ⟨va,u,z,d,ld,a⟩ := gb10_sve_load_index_both H matched host wb aligned view p hp hit ok above px isLoad
  obtain ⟨vb,v,t,e,byte,st,b⟩ :=
    gb10_sve_store_index H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above₂ py isStore
  refine ⟨va,vb,u,z,v,t,d,e,byte,ld,st,?_⟩
  intro eq α old new other accesses bytes copy obs
  subst vb
  have maps : xs.map addr = ys.map addr := by
    apply List.ext_getElem (by simp [lx,ly])
    intro i hi hj
    simp only [List.length_map] at hi hj
    simp only [List.getElem_map]
    have ax : xs.length - i ≤ (va - addr xs[i]).toNat ∧ (va - addr xs[i]).toNat + i ≤ 15 := a i hi
    have ay : ys.length - i ≤ (va - addr ys[i]).toNat ∧ (va - addr ys[i]).toNat + i ≤ 15 := b i hj
    exact (BitVec.sub_right_inj va).mp (BitVec.eq_of_toNat_eq (by omega))
  have absent : va ∉ xs.map addr := by
    intro mem
    obtain ⟨r,hr,eq⟩ := List.mem_map.mp mem
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
    have lim : xs.length - i ≤ (va - addr xs[i]).toNat := (a i hi).1
    rw [eq,BitVec.sub_self] at lim
    change xs.length - i ≤ 0 at lim
    omega
  have rule (payload : BitVec 64 → α) (x) :
      (x ∈ xs.map addr → copy payload x = payload x) ∧
      (x ∉ xs.map addr → copy payload x = old x) := by
    rw [maps,← List.take_length (l := ys)]
    exact (gb10_sve_store_prefix_mem H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂
      isStore (fun a => BitVec.ofNat 64 (a.getD 0)) old payload ys.length x).2
  have p := (rule new va).2 absent
  have q := (rule other va).2 absent
  refine ⟨absent,p,q,?_⟩
  unfold obs
  rw [List.map_inj_left]
  constructor
  · intro equal x hx
    have h : copy new x = copy other x := congrArg Prod.snd (equal x (List.mem_append_left _ hx))
    rwa [(rule new x).1 hx,(rule other x).1 hx] at h
  · intro equal x hx
    apply congrArg (Prod.mk x)
    rcases List.mem_append.mp hx with mem | mem
    · rw [(rule new x).1 mem,(rule other x).1 mem,equal x mem]
    · rw [List.mem_singleton.mp mem,p,q]

end IsaWitness.Chip.GB10
end
