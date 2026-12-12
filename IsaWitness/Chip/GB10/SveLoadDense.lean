/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveLoadHoles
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
theorem gb10_sve_load_dense {real : Type} [SailReal real]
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
    ∃ (va : BitVec 64) (u z : State) (d : AccessDescriptor), ∃ pre last,
      Mem_read va 1 d u = .error (.User (.Error_ExceptionTaken ())) z ∧
      rows = pre ++ [last] ∧
      let dist := fun r => (va - addr r).toNat
      (addr last).toNat / 4096 ≠ va.toNat / 4096 →
      rows.length = 15 - va.toNat % 4096 →
      dist last = va.toNat % 4096 + 1 ∧ (addr last).toNat % 4096 = 4095 ∧
      ∀ i : Nat, va.toNat % 4096 < i → i ≤ 15 → ∃ r ∈ rows, dist r = i ∧
        addr r = va - BitVec.ofNat 64 i ∧
        ((addr r).toNat / 4096 + 1) % 2^52 = va.toNat / 4096 := by
  intro above pos isLoad rows addr
  obtain ⟨va,u,z,d,pre,last,call,split,sum,budget⟩ :=
    gb10_sve_load_holes H matched host wb aligned view p hp hit ok above pos isLoad
  refine ⟨va,u,z,d,pre,last,call,split,?_⟩
  intro dist crossing maximum
  let candidates := List.range' (dist last) (16 - dist last)
  let holes := candidates.filter fun i => !(rows.map dist).contains i
  have total : dist last + rows.length + holes.length = 16 := sum
  have tight : va.toNat % 4096 + rows.length + holes.length +
      (4095 - (addr last).toNat % 4096) = 15 := budget crossing
  change 0 < rows.length at pos
  have gap : dist last = va.toNat % 4096 + 1 := by omega
  have empty : holes.length = 0 := by omega
  refine ⟨gap,by omega,?_⟩
  intro i lo hi
  have mem : i ∈ candidates := by
    unfold candidates
    rw [List.mem_range'_1]
    omega
  have present : i ∈ rows.map dist := by
    apply Classical.byContradiction
    intro absent
    have lost : i ∈ holes := List.mem_filter.mpr ⟨mem,by simp [List.contains_iff_mem,absent]⟩
    exact List.ne_nil_of_mem lost (List.length_eq_zero_iff.mp empty)
  obtain ⟨r,hr,eq⟩ := List.mem_map.mp present
  refine ⟨r,hr,eq,?_⟩
  change (va - addr r).toNat = i at eq
  have x := va.isLt
  have y := (addr r).isLt
  rw [BitVec.toNat_sub] at eq
  constructor
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub,show (BitVec.ofNat 64 i).toNat = i by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]]
    omega
  · omega

end IsaWitness.Chip.GB10
end
