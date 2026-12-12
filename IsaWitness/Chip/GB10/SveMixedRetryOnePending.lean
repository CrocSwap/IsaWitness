/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveMixedPendingWindow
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
theorem gb10_sve_mixed_retry_one_pending {real : Type} [SailReal real]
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
    (p.key = ld1bBrKey ∨ p.key = ld1bBiKey) →
    (p₂.key = st1bBrKey ∨ p₂.key = st1bBiKey) →
    final.regs.PSTATE.EL ≠ EL0 → final₂.regs.PSTATE.EL ≠ EL0 →
    let xs := dataVATraceV3 (eventDelta s final)
    let ys := dataVATraceV3 (eventDelta s₂ final₂)
    let addr := fun r : Option Nat × Nat × Bool => BitVec.ofNat 64 (r.1.getD 0)
    0 < xs.length → 0 < ys.length →
    ∃ (va vb : BitVec 64) (u z v t : State) (d e : AccessDescriptor) (byte : BitVec 8),
      Mem_read va 1 d u = .error (.User (.Error_ExceptionTaken ())) z ∧
      Mem_set vb 1 e byte v = .error (.User (.Error_ExceptionTaken ())) t ∧
      let accesses := ys.map fun r => (r.2.2,addr r,r.2.1)
      let bytes := accesses.flatMap fun a =>
        (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
      ∀ (α : Type) (old new : BitVec 64 → α) (m n : Nat),
        let atCut := fun k => if (true,va) ∈ bytes.take k then new va else old va
        atCut m ≠ atCut (m+1) → atCut n ≠ atCut (n+1) →
        m = n ∧ ∃ h : m < ys.length, addr ys[m] = va := by
  intro isLoad isStore above above₂ xs ys addr px py
  obtain ⟨va,vb,u,z,v,t,d,e,byte,ld,st,law⟩ :=
    gb10_sve_mixed_pending_window H matched host wb aligned view p hp hit ok
      H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ isLoad isStore above above₂ px py
  refine ⟨va,vb,u,z,v,t,d,e,byte,ld,st,?_⟩
  intro accesses bytes α old new m n atCut hm hn
  have ordered (i j : Nat) (hi : atCut i ≠ atCut (i+1)) (hj : atCut j ≠ atCut (j+1)) : j ≤ i := by
    apply Nat.le_of_not_gt
    intro lt
    have early : (true,va) ∈ bytes.take (i+1) := by
      apply Classical.byContradiction
      intro no
      have miss : (true,va) ∉ bytes.take i :=
        fun h => no ((List.take_prefix_take_left (Nat.le_succ i)).subset h)
      exact hi (by simp [atCut,miss,no])
    have later : (true,va) ∈ bytes.take j := (List.take_prefix_take_left lt).subset early
    have next := (List.take_prefix_take_left (Nat.le_succ j)).subset later
    exact hj (by simp [atCut,later,next])
  refine ⟨Nat.le_antisymm (ordered n m hn hm) (ordered m n hm hn),?_⟩
  obtain ⟨_,_,i,h,lo,up,eq,_⟩ := law α old new m (m+1) (Nat.le_succ m) hm
  have same : i = m := by omega
  subst i
  exact ⟨h,eq⟩

end IsaWitness.Chip.GB10
end
