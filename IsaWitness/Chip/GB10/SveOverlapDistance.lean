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
open scoped List

theorem gb10_sve_overlap_distance {real : Type} [SailReal real]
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
    ∀ first rest first₂ rest₂, dataVATraceV3 (eventDelta s final) = first :: rest →
      dataVATraceV3 (eventDelta s₂ final₂) = first₂ :: rest₂ →
      ∀ va : Nat, some va ∈ (first :: rest).map Prod.fst →
        some va ∈ (first₂ :: rest₂).map Prod.fst →
      let x := BitVec.ofNat 64 (first.1.getD 0)
      let y := BitVec.ofNat 64 (first₂.1.getD 0)
      (x - y).toNat ≤ 15 ∨ (y - x).toNat ≤ 15 := by
  intro first rest first₂ rest₂ left right va mem mem₂ x y
  let v := BitVec.ofNat 64 va
  have near {a : Option Nat × Nat × Bool} {tail : List (Option Nat × Nat × Bool)}
      (order : (a :: tail).Pairwise fun u w =>
        let d := (BitVec.ofNat 64 (w.1.getD 0) - BitVec.ofNat 64 (u.1.getD 0)).toNat
        0 < d ∧ d ≤ 15)
      (seen : some va ∈ (a :: tail).map Prod.fst) :
      (v - BitVec.ofNat 64 (a.1.getD 0)).toNat ≤ 15 := by
    obtain ⟨row,hr,eq⟩ := List.mem_map.mp seen
    rcases List.mem_cons.mp hr with rfl | hr
    · rw [eq]
      change (v - v).toNat ≤ 15
      rw [BitVec.sub_self]; decide
    have step := ((List.pairwise_cons.mp order).1 row hr).2
    rw [eq] at step
    exact step
  have ord := gb10_sve_trace_distance H matched host wb aligned view p hp hit ok
  have ord₂ := gb10_sve_trace_distance H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂
  rw [left] at ord
  rw [right] at ord₂
  have ax : (v - x).toNat ≤ 15 := near ord mem
  have ay : (v - y).toNat ≤ 15 := near ord₂ mem₂
  have ordered (a b : BitVec 64) (hi : (v - b).toNat ≤ 15)
      (le : (v - a).toNat ≤ (v - b).toNat) : (a - b).toNat ≤ 15 := by
    have cancel : v - (v - a) = a := by
      calc
        _ = (v - a) + a - (v - a) := by rw [BitVec.sub_add_cancel]
        _ = a := by rw [BitVec.add_comm,BitVec.add_sub_cancel]
    have sub : (v - b) - (v - a) = a - b := by
      rw [BitVec.sub_sub,BitVec.add_comm b,← BitVec.sub_sub,cancel]
    rw [← sub,BitVec.toNat_sub]
    omega
  exact (Nat.le_total (v - x).toNat (v - y).toNat).imp (ordered x y ay) (ordered y x ax)

end IsaWitness.Chip.GB10
end
