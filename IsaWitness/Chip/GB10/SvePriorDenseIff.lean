/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveCrossHoles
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
theorem gb10_sve_prior_dense_iff {real : Type} [SailReal real]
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
    ∃ (va : BitVec 64) (u z : State) (d : AccessDescriptor) (byte : BitVec 8), ∃ pre last,
      Mem_set va 1 d byte u = .error (.User (.Error_ExceptionTaken ())) z ∧
      rows = pre ++ [last] ∧
      let dist := fun r => (va - addr r).toNat
      (dist last = 16 - rows.length ↔
        ∀ i, dist last ≤ i → i ≤ 15 → ∃ r ∈ rows, dist r = i) := by
  intro above pos store rows addr
  obtain ⟨va,u,z,d,byte,pre,last,call,split,total,_⟩ :=
    gb10_sve_cross_holes H matched host wb aligned view p hp hit ok above pos store
  refine ⟨va,u,z,d,byte,pre,last,call,split,?_⟩
  intro dist
  let candidates := List.range' (dist last) (16 - dist last)
  let holes := candidates.filter fun i => !(rows.map dist).contains i
  change dist last + rows.length + holes.length = 16 at total
  have missing (i : Nat) : i ∈ holes ↔ (dist last ≤ i ∧ i ≤ 15) ∧ i ∉ rows.map dist := by
    have range : i ∈ candidates ↔ dist last ≤ i ∧ i ≤ 15 := by
      unfold candidates
      rw [List.mem_range'_1]
      omega
    simp [holes,range]
  constructor
  · intro tight i lo hi
    have nil : holes = [] := List.eq_nil_of_length_eq_zero (by omega)
    apply List.mem_map.mp
    apply Classical.byContradiction
    intro miss
    have mem := (missing i).mpr ⟨⟨lo,hi⟩,miss⟩
    simp [nil] at mem
  · intro dense
    have nil : holes = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro i h
      obtain ⟨⟨lo,hi⟩,miss⟩ := (missing i).mp h
      exact miss (List.mem_map.mpr (dense i lo hi))
    rw [nil,List.length_nil] at total
    omega

end IsaWitness.Chip.GB10
end
