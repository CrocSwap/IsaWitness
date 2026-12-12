/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveStoreIndex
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
theorem gb10_sve_store_index_gap {real : Type} [SailReal real]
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
    ∃ (va : BitVec 64) (u z : State) (d : AccessDescriptor) (byte : BitVec 8),
      Mem_set va 1 d byte u = .error (.User (.Error_ExceptionTaken ())) z ∧
      let dist := fun r => (va - addr r).toNat
      (∀ i (hi : i < rows.length), 0 < dist rows[i] ∧ rows.length - i ≤ dist rows[i] ∧
        dist rows[i] + i ≤ 15) ∧
      ∀ i j (hi : i < rows.length) (hj : j < rows.length), i < j →
        dist rows[j] < dist rows[i] ∧ j - i ≤ (addr rows[j] - addr rows[i]).toNat ∧
        (addr rows[j] - addr rows[i]).toNat + dist rows[j] = dist rows[i] := by
  intro above pos isStore rows addr
  obtain ⟨va,u,z,d,byte,call,_,near⟩ :=
    gb10_sve_store_next_va H matched host wb aligned view p hp hit ok above pos isStore
  refine ⟨va,u,z,d,byte,call,?_⟩
  intro dist
  have decreasing : rows.Pairwise (fun a b => dist b < dist a) := by
    have order : rows.Pairwise (fun a b =>
        0 < (addr b - addr a).toNat ∧ (addr b - addr a).toNat ≤ 15) :=
      gb10_sve_trace_distance H matched host wb aligned view p hp hit ok
    refine order.imp_of_mem ?_
    intro r last hr hl cross
    have earlier : (va - addr r).toNat ≤ 15 := (near r hr).2
    have later : (va - addr last).toNat ≤ 15 := (near last hl).2
    have a := (addr r).isLt
    have b := (addr last).isLt
    have c := va.isLt
    unfold dist
    simp only [BitVec.toNat_sub] at earlier later cross ⊢
    omega
  refine ⟨fun i hi => ⟨(near _ (List.getElem_mem hi)).1,
    sve_distance_index dist rows near decreasing i hi⟩,?_⟩
  intro i j hi hj lt
  have dec := List.pairwise_iff_getElem.mp decreasing
  have lower (k : Nat) (hk : k < rows.length) (le : i ≤ k) :
      dist rows[k] + k ≤ dist rows[i] + i := by
    induction k with
    | zero =>
      have eq : i = 0 := by omega
      subst i
      exact Nat.le_refl _
    | succ k ih =>
      by_cases eq : i = k+1
      · subst i; exact Nat.le_refl _
      have prev : k < rows.length := by omega
      have step := dec k (k+1) prev hk (Nat.lt_succ_self _)
      have recBound := ih prev (by omega)
      omega
  have gap := lower j hj (Nat.le_of_lt lt)
  refine ⟨dec i j hi hj lt,?_⟩
  have x := (addr rows[i]).isLt
  have y := (addr rows[j]).isLt
  have zlim := va.isLt
  unfold dist at gap ⊢
  simp only [BitVec.toNat_sub] at gap ⊢
  omega

end IsaWitness.Chip.GB10
end
