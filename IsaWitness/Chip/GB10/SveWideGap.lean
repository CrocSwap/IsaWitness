/- SPDX-License-Identifier: Apache-2.0 -/
module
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
theorem gb10_sve_wide_gap {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    {before after : List (Option Nat × Nat × Bool)} {a b : Option Nat × Nat × Bool}
    (consecutive : dataVATraceV3 (eventDelta s final) = before ++ a :: b :: after)
    (gap : (BitVec.ofNat 64 (b.1.getD 0) - BitVec.ofNat 64 (a.1.getD 0)).toNat = 15) :
    before = [] ∧ after = [] ∧ (dataVATraceV3 (eventDelta s final)).length = 2 := by
  have pair := gb10_sve_trace_distance H matched host wb aligned view p hp hit ok
  rw [consecutive,List.pairwise_append] at pair
  have limit (x y z : BitVec 64)
      (xy : 0 < (y - x).toNat ∧ (y - x).toNat ≤ 15)
      (yz : 0 < (z - y).toNat ∧ (z - y).toNat ≤ 15)
      (xz : (z - x).toNat ≤ 15) :
      (y - x).toNat < 15 ∧ (z - y).toNat < 15 := by
    have chain : (z - y) + (y - x) = z - x := by
      rw [BitVec.sub_eq_add_neg y x,← BitVec.add_assoc,BitVec.sub_add_cancel,BitVec.sub_eq_add_neg]
    rw [← chain,BitVec.toNat_add,Nat.mod_eq_of_lt (by omega)] at xz
    omega
  obtain ⟨ab,tail⟩ := List.pairwise_cons.mp pair.2.1
  have near := ab b (by simp)
  have left : before = [] := by
    apply Classical.byContradiction
    intro h
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ h
    have prior := pair.2.2 x hx
    exact (Nat.ne_of_lt (limit _ _ _ (prior a (by simp)) near (prior b (by simp)).2).2) gap
  have right : after = [] := by
    apply Classical.byContradiction
    intro h
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ h
    have bx := (List.pairwise_cons.mp tail).1 x hx
    exact (Nat.ne_of_lt (limit _ _ _ near bx (ab x (List.mem_cons_of_mem _ hx)).2).1) gap
  exact ⟨left,right,by simp [consecutive,left,right]⟩

end IsaWitness.Chip.GB10
end
