/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveAliasedFailure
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
theorem gb10_sve_constant_fault {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    final.regs.PSTATE.EL ≠ EL0 → (p.key = st1bBrKey ∨ p.key = st1bBiKey) →
    let rows := dataVATraceV3 (eventDelta s final)
    rows ≠ [] →
    ∃ (va : BitVec 64) (u z : State) (d : AccessDescriptor) (byte : BitVec 8),
      Mem_set va 1 d byte u = .error (.User (.Error_ExceptionTaken ())) z ∧
      some va.toNat ∉ rows.map Prod.fst ∧
      ∀ cell : BitVec 64,
      let project := fun _ : Option Nat => cell
      let target := project (some va.toNat)
      let accesses := rows.map fun r => (r.2.2,project r.1,r.2.1)
      let bytes := accesses.flatMap fun a =>
        (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
      ∀ k, 0 < k → (true,target) ∈ bytes.take k ∧
        ∀ (before payload : BitVec 64 → BitVec 8),
          (if (true,target) ∈ bytes.take k then payload target else before target) = payload target := by
  intro above store rows positive
  obtain ⟨va,u,z,d,byte,call,absent,aliases⟩ :=
    gb10_sve_aliased_failure H matched host wb aligned view p hp hit ok above store positive
  refine ⟨va,u,z,d,byte,call,absent,?_⟩
  intro cell project target accesses bytes k pos
  obtain ⟨first,tail,eq⟩ := List.exists_cons_of_ne_nil positive
  have mem : first ∈ rows.take k := by
    rw [eq]
    cases k with
    | zero => omega
    | succ i => simp
  have diff : first.1 ≠ some va.toNat :=
    fun e => absent (List.mem_map.mpr ⟨first,List.take_subset k rows mem,e⟩)
  have hitCell : (true,target) ∈ bytes.take k :=
    (aliases project k).mpr ⟨first,mem,diff,rfl⟩
  exact ⟨hitCell,fun _ _ => ite_eq_left hitCell⟩

end IsaWitness.Chip.GB10
end
