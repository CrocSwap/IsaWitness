/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveTraceDistance
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Leak IsaWitness.Std.Exception.SvcDecode
set_option autoImplicit false
set_option maxRecDepth 16000
open Forms.Sve
open scoped List
theorem gb10_sve_line_aligned {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    {va : Nat} {wr : Bool} {tail : List (Option Nat × Nat × Bool)}
    (first : dataVATraceV3 (eventDelta s final) = (some va,1,wr) :: tail)
    (boundary : va % 64 = 0) :
    ∀ row ∈ dataVATraceV3 (eventDelta s final), ∃ addr : Nat,
      row = (some addr,1,wr) ∧ va ≤ addr ∧ addr ≤ va + 15 ∧ addr / 64 = va / 64 := by
  obtain ⟨start,write,sub⟩ := gb10_sve_trace_span H matched host wb aligned view p hp hit ok
  have pairs := gb10_sve_trace_distance H matched host wb aligned view p hp hit ok
  rw [first] at sub pairs ⊢
  obtain ⟨i,_,e⟩ := List.mem_map.mp (sub.subset List.mem_cons_self)
  cases e
  intro row hr
  rcases List.mem_cons.mp hr with rfl | ht
  · exact ⟨_,rfl,Nat.le_refl _,Nat.le_add_right _ _,rfl⟩
  have d := ((List.pairwise_cons.mp pairs).1 row ht).2
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp (sub.subset hr)
  let a := start + BitVec.ofInt 64 i
  let b := start + BitVec.ofInt 64 j
  change (BitVec.ofNat 64 b.toNat - BitVec.ofNat 64 a.toNat).toNat ≤ 15 at d
  change a.toNat % 64 = 0 at boundary
  rw [BitVec.ofNat_toNat,BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.setWidth_eq,BitVec.toNat_sub] at d
  have ha := a.isLt
  have hb := b.isLt
  refine ⟨b.toNat,rfl,?_⟩
  change a.toNat ≤ b.toNat ∧ b.toNat ≤ a.toNat + 15 ∧ b.toNat / 64 = a.toNat / 64
  omega

end IsaWitness.Chip.GB10
end
