/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveLoadDistOrder
public import IsaWitness.Chip.GB10.SveStoreIndex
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

theorem gb10_sve_load_tight_index {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    final.regs.PSTATE.EL ≠ EL0 → 0 < (dataVATraceV3 (eventDelta s final)).length →
    (p.key = ld1bBrKey ∨ p.key = ld1bBiKey) →
    let rows := dataVATraceV3 (eventDelta s final)
    let addr := fun r : Option Nat × Nat × Bool => BitVec.ofNat 64 (r.1.getD 0)
    ∃ (va : BitVec 64) (u z : State) (d : AccessDescriptor),
      Mem_read va 1 d u = .error (.User (.Error_ExceptionTaken ())) z ∧
      (∀ last (hl : last < rows.length), last + 1 = rows.length →
        (va - addr rows[last]).toNat + rows.length = 16 → ∀ i (h : i < rows.length),
        (va - addr rows[i]).toNat = 15 - i ∧
        addr rows[i] = va - BitVec.ofNat 64 (15 - i)) := by
  intro above pos isLoad rows addr
  obtain ⟨va,u,z,d,call,near,order⟩ :=
    gb10_sve_load_dist_order H matched host wb aligned view p hp hit ok above pos isLoad
  refine ⟨va,u,z,d,call,?_⟩
  intro last hl endIdx tight
  let dist := fun r => (va - addr r).toNat
  have exactDist (k i : Nat) (h : i < rows.length) (sum : i + k = last) :
      dist rows[i] + i = 15 := by
    induction k generalizing i with
    | zero =>
      have same : i = last := by omega
      subst i
      change dist rows[last] + rows.length = 16 at tight
      omega
    | succ k ih =>
      have hn : i+1 < rows.length := by omega
      have next := ih (i+1) hn (by omega)
      have lt : dist rows[i+1] < dist rows[i] :=
        List.pairwise_iff_getElem.mp order i (i+1) h hn (by omega)
      have cap := (sve_distance_index dist rows near order i h).2
      omega
  intro i h
  have e := exactDist (last - i) i h (by omega)
  have eq : dist rows[i] = 15 - i := by omega
  refine ⟨eq,?_⟩
  rw [← eq]
  unfold dist
  rw [BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have sub (a b : BitVec 64) : a - (a - b) = b := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub]
    omega
  exact (sub _ _).symm
end IsaWitness.Chip.GB10
end
