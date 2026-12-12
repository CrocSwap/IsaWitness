/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveLoadDistOrder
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
theorem gb10_sve_load_index_gap {real : Type} [SailReal real]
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
      ∀ (i j : Nat) (hi : i < rows.length) (hj : j < rows.length), i < j →
        j - i ≤ (addr rows[j] - addr rows[i]).toNat ∧
        (va - addr rows[j]).toNat + (j - i) ≤ (va - addr rows[i]).toNat := by
  intro above pos load rows addr
  obtain ⟨va,u,z,d,call,_,ord⟩ :=
    gb10_sve_load_dist_order H matched host wb aligned view p hp hit ok above pos load
  refine ⟨va,u,z,d,call,?_⟩
  intro i j hi hj lt
  have step : ∀ k (hk : k < rows.length), i ≤ k →
      (va - addr rows[k]).toNat + (k - i) ≤ (va - addr rows[i]).toNat := by
    intro k
    induction k with
    | zero => intro hk le; have : i = 0 := by omega
              subst i; simp
    | succ k ih =>
      intro hk le
      by_cases eq : i = k+1
      · subst i; simp
      have prev : k < rows.length := by omega
      have h := ih prev (by omega)
      have dec : (va - addr rows[k+1]).toNat < (va - addr rows[k]).toNat :=
        List.pairwise_iff_getElem.mp ord k (k+1) prev hk (by omega)
      omega
  have bound := step j hj (by omega)
  refine ⟨?_,bound⟩
  have x := (addr rows[i]).isLt
  have y := (addr rows[j]).isLt
  have zlim := va.isLt
  simp only [BitVec.toNat_sub] at bound ⊢
  omega

end IsaWitness.Chip.GB10
end
