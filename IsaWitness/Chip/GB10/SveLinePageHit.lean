/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveAliasedFailure
public import IsaWitness.Chip.GB10.SveTraceSpan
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
theorem gb10_sve_line_page_hit {real : Type} [SailReal real]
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
      let line := fun v : Option Nat => BitVec.ofNat 64 ((v.getD 0) / 64)
      let page := fun v : Option Nat => BitVec.ofNat 64 ((v.getD 0) / 4096)
      let bytes := fun project : Option Nat → BitVec 64 =>
        (rows.map fun r => (r.2.2,project r.1,r.2.1)).flatMap fun a =>
          (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
      ∀ k, (true,line (some va.toNat)) ∈ (bytes line).take k →
        (true,page (some va.toNat)) ∈ (bytes page).take k := by
  intro above store rows pos
  obtain ⟨va,u,z,d,byte,call,miss,seen⟩ :=
    gb10_sve_aliased_failure H matched host wb aligned view p hp hit ok above store pos
  refine ⟨va,u,z,d,byte,call,miss,?_⟩
  intro line page bytes k h
  obtain ⟨r,hr,diff,eq⟩ := (seen line k).mp h
  apply (seen page k).mpr
  refine ⟨r,hr,diff,?_⟩
  have bound : r.1.getD 0 < 2^64 := by
    obtain ⟨start,wr,span⟩ := gb10_sve_trace_span H matched host wb aligned view p hp hit ok
    obtain ⟨i,_,e⟩ := List.mem_map.mp (span.subset (List.mem_of_mem_take hr))
    rw [← e]
    exact (start + BitVec.ofInt 64 i).isLt
  have same := congrArg BitVec.toNat eq
  simp only [line,Option.getD_some,BitVec.toNat_ofNat] at same
  unfold page
  apply congrArg (BitVec.ofNat 64)
  simp only [Option.getD_some]
  have lim := va.isLt
  omega
end IsaWitness.Chip.GB10
end
