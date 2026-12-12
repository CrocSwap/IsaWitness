/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveStoreNextVA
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
private theorem across (a b : BitVec 64) (near : (b - a).toNat ≤ 15)
    (miss : a.toNat / 4096 ≠ b.toNat / 4096) :
    4081 ≤ a.toNat % 4096 ∧ b.toNat % 4096 ≤ 14 := by
  have ha := a.isLt
  have hb := b.isLt
  rw [BitVec.toNat_sub] at near
  omega

theorem gb10_sve_page_distinct {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    final.regs.PSTATE.EL ≠ EL0 → 0 < (dataVATraceV3 (eventDelta s final)).length →
    (p.key = st1bBrKey ∨ p.key = st1bBiKey) →
    let rows := dataVATraceV3 (eventDelta s final)
    let addr := fun r : Option Nat × Nat × Bool => BitVec.ofNat 64 (r.1.getD 0)
    let off := fun a : BitVec 64 => a.toNat % 4096
    ∃ (va : BitVec 64) (u z : State) (d : AccessDescriptor) (byte : BitVec 8),
      Mem_set va 1 d byte u = .error (.User (.Error_ExceptionTaken ())) z ∧
      ((rows.map addr ++ [va]).map off).Nodup ∧
      ((∀ r ∈ rows, (addr r).toNat / 4096 ≠ va.toNat / 4096) →
        ∀ r ∈ rows, 4081 ≤ off (addr r) ∧ off va ≤ 14 ∧ off (addr r) ≠ off va) := by
  intro above pos store rows addr off
  obtain ⟨va,u,z,d,byte,call,_,near⟩ :=
    gb10_sve_store_next_va H matched host wb aligned view p hp hit ok above pos store
  have sep (a b : BitVec 64) (lo : 0 < (b - a).toNat) (hi : (b - a).toNat ≤ 15) :
      off a ≠ off b := by
    have ha := a.isLt
    have hb := b.isLt
    rw [BitVec.toNat_sub] at lo hi
    unfold off
    omega
  refine ⟨va,u,z,d,byte,call,?_,?_⟩
  · apply List.pairwise_map.mpr
    apply List.pairwise_append.mpr
    refine ⟨?_,by simp,?_⟩
    · apply List.pairwise_map.mpr
      exact (gb10_sve_trace_distance H matched host wb aligned view p hp hit ok).imp
        (fun h => sep _ _ h.1 h.2)
    · intro a ha b hb
      obtain ⟨r,h,rfl⟩ := List.mem_map.mp ha
      obtain rfl := List.mem_singleton.mp hb
      exact sep _ _ (near r h).1 (near r h).2
  · intro miss r h
    obtain ⟨hi,lo⟩ := across (addr r) va (near r h).2 (miss r h)
    exact ⟨hi,lo,sep _ _ (near r h).1 (near r h).2⟩

end IsaWitness.Chip.GB10
end
