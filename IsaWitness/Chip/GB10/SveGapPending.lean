/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveGapRetires
public import IsaWitness.Chip.GB10.SveCutFootprint
public import IsaWitness.Chip.GB10.SveFullTraceRetires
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
theorem gb10_sve_gap_pending {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    ∀ project : Option Nat → BitVec 64,
    let accesses := (dataVATraceV3 (eventDelta s final)).map fun row =>
      (row.2.2,project row.1,row.2.1)
    let bytes := accesses.flatMap fun a =>
      (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
    let commit := fun (before newMem : BitVec 64 → BitVec 8) (n : Nat) (va : BitVec 64) =>
      if (true,va) ∈ bytes.take n then newMem va else before va
    ∀ before newMem k (changed : List (BitVec 64)), k < bytes.length →
      changed.Nodup → 14 ≤ changed.length →
      (∀ va ∈ changed, commit before newMem k va ≠ before va) →
      (¬ ∃ (start : BitVec 64) (wr : Bool), dataVATraceV3 (eventDelta s final) =
        (List.range' 0 15).map (fun i : Nat => (some (start + BitVec.ofInt 64 i).toNat,1,wr))) →
      final.regs.PSTATE.EL = EL0 ∧ cycleA64Word s = some w ∧
      final.regs._PC = s.regs._PC + 4#64 ∧
      ∃ drawn sF sX t u, ReachExec s sF sX drawn w ∧
        (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .ok () t ∧
        PMUEvent PMU_EVENT_INST_RETIRED t = .ok () u ∧ userEnd u = .ok () final := by
  intro project accesses bytes commit before newMem k changed strict unique count diff gap
  have bound := (gb10_sve_cut_footprint H matched host wb aligned view p hp hit ok
    project before newMem k changed unique diff).1
  have flat : bytes = (dataVATraceV3 (eventDelta s final)).map (fun row => (row.2.2,project row.1)) :=
    (gb10_sve_byte_cut H matched host wb aligned view p hp hit ok project
      (fun xs n => xs.take n) (fun n => by simp) (fun _ _ _ => rfl)
      (fun _ _ _ _ => rfl) k).2.1
  have lim := (gb10_sve_byte_events H matched host wb aligned view p hp hit ok).1
  rw [flat,List.length_map] at strict
  by_cases full : (dataVATraceV3 (eventDelta s final)).length = 16
  · exact (gb10_sve_full_trace_retires H matched host wb aligned view p hp hit ok).2 full
  · exact gb10_sve_gap_retires H matched host wb aligned view p hp hit ok (by omega) gap

end IsaWitness.Chip.GB10
end
