/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveDataObserved
public import IsaWitness.Chip.GB10.Ld1bBrFullTrace
public import IsaWitness.Chip.GB10.Ld1bBiFullTrace
public import IsaWitness.Chip.GB10.St1bBrFullTrace
public import IsaWitness.Chip.GB10.St1bBiFullTrace
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.Ld1bBr.Body
import all IsaWitness.Std.Forms.Sve.St1bBr.Body
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Body
import all IsaWitness.Std.Forms.Sve.St1bBi.Body
public import IsaWitness.Chip.GB10.SvePendingCount
public import IsaWitness.Chip.GB10.SveFullTraceRetires
import all IsaWitness.Std.Forms.Sve.Bytes.Read
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Leak IsaWitness.Std.Exception.SvcDecode
set_option autoImplicit false
set_option maxRecDepth 16000
open Forms.Sve Forms.Sve.Bytes
theorem gb10_sve_pending_retires {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (project : Option Nat → BitVec 64)
    (cut : List (Bool × BitVec 64 × Nat) → Nat → List (Bool × BitVec 64 × Nat))
    (nil : ∀ n, cut [] n = [])
    (zero : ∀ wr va tail, cut ((wr,va,1) :: tail) 0 = [])
    (step : ∀ wr va tail n, cut ((wr,va,1) :: tail) (n+1) = (wr,va,1) :: cut tail n)
    :
    let rows := dataVATraceV3 (eventDelta s final)
    let xs := rows.map fun row => (row.2.2,project row.1,row.2.1)
    let counts := List.range' 1 (rows.length - 1)
    let obs := counts.map (cut xs)
    obs.length = 15 →
      final.regs.PSTATE.EL = EL0 ∧ final.regs._PC = s.regs._PC + 4#64 ∧
      ((∃ x : Ld1bBr.Fields, Ld1bBr.encode x = w ∧
        ∀ i : Nat, i < 16 → Mask.active (pValue (Ld1bBr.pg x) 16 s.regs) 8 i = true) ∨
      (∃ x : Ld1bBi.Fields, Ld1bBi.encode x = w ∧
        ∀ i : Nat, i < 16 → Mask.active (pValue (Ld1bBi.pg x) 16 s.regs) 8 i = true) ∨
      (∃ x : St1bBr.Fields, St1bBr.encode x = w ∧
        ∀ i : Nat, i < 16 → Mask.active (pValue (St1bBr.pg x) 16 s.regs) (St1bBr.width x) i = true) ∨
      (∃ x : St1bBi.Fields, St1bBi.encode x = w ∧
        ∀ i : Nat, i < 16 → Mask.active (pValue (St1bBi.pg x) 16 s.regs) (St1bBi.width x) i = true)) := by
  intro rows xs counts obs size
  have len : obs.length = rows.length - 1 :=
    (gb10_sve_pending_count H matched host wb aligned view p hp hit ok project cut nil zero step).2.1
  have full : (dataVATraceV3 (eventDelta s final)).length = 16 := by change rows.length = 16; omega
  obtain ⟨user,_,pc,_⟩ := (gb10_sve_full_trace_retires H matched host wb aligned view p hp hit ok).2 full
  refine ⟨user,pc,?_⟩
  have empty : dataVATraceV3 (eventDelta s final) ≠ [] := by
    intro eq
    rw [eq] at full
    exact Nat.zero_ne_add_one 15 full
  have key := (gb10_sve_data_observed H matched host aligned view p hp hit ok empty).2.2.1
  simp only [patterns,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exfalso; revert key; decide +kernel
  · exfalso; revert key; decide +kernel
  · exfalso; revert key; decide +kernel
  · exfalso; revert key; decide +kernel
  · obtain ⟨_,_,x,word,_,on,_⟩ := gb10_ld1bBr_full_trace H matched aligned view host wb hit ok full
    exact .inl ⟨x,word,on⟩
  · obtain ⟨_,_,x,word,on,_⟩ := gb10_ld1bBi_full_trace H matched aligned view host wb hit ok full
    exact .inr (.inl ⟨x,word,on⟩)
  · obtain ⟨_,x,word,_,_,on,_⟩ := gb10_st1bBr_full_trace H matched host wb aligned view hit ok full
    exact .inr (.inr (.inl ⟨x,word,on⟩))
  · obtain ⟨_,_,x,word,_,on,_⟩ := gb10_st1bBi_full_trace H matched aligned view host wb hit ok full
    exact .inr (.inr (.inr ⟨x,word,on⟩))

end IsaWitness.Chip.GB10
end
