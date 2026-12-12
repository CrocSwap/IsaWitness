/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Chip.GB10.SveFetchRegisters
import all IsaWitness.Std.Forms.Sve.Bytes.Base
public import IsaWitness.Chip.GB10.SveFetchWB
public import IsaWitness.Chip.GB10.SveSuccessEvents
public import IsaWitness.Chip.GB10.Ld1bBrMaskBound
public import IsaWitness.Chip.GB10.SveRecoverLanes
public import IsaWitness.Chip.GB10.SveGb10Length
public import IsaWitness.Chip.GB10.Ld1bBrErrorPrefix
public import IsaWitness.Chip.GB10.SveObservedEvents
public import IsaWitness.Chip.GB10.SveInterruptEvents
public import IsaWitness.Chip.GB10.SveWordIff
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Forms.Sve.Bytes.Read
public import IsaWitness.Chip.GB10.SvePatternFrame
public import IsaWitness.Chip.GB10.SvePatternNext
public import IsaWitness.Chip.GB10.SveStageOneEntry
public import IsaWitness.Chip.GB10.Ld1bBrPatternWalk
public import IsaWitness.Chip.GB10.Ld1bBrStageOneFrame
import all IsaWitness.Chip.GB10.SveFetchLength
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Forms.Sve.Ld1bBr.Body
import all IsaWitness.Std.Forms.Sve.Ld1bBr.Encode
import all IsaWitness.Std.Forms.Sve.Write.Predicate
import all IsaWitness.Std.Kit.SimdLengthQuery
public import IsaWitness.Chip.GB10.SveWordRetires
public import IsaWitness.Chip.GB10.SveRetiredMemory
public import IsaWitness.Chip.GB10.SveRetiredRegs
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.UserView.Cycle.Internal.CycleNoME
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate

open Forms.Sve Forms.Sve.Ld1bBr SimdLength Forms.Sve.Bytes
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000

open IsaWitness.Std.Leak
theorem gb10_ld1bBr_prefix_mask {real : Type} [SailReal real]
    {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (hit : w &&& ld1bBr.mask = ld1bBr.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (x : Fields) (encoded : encode x = w) :
    let mask := pValue (pg x) 16 s.regs
    let start := Sail.BitVec.addInt (Bytes.base x.rn s.regs) (offset x.rm s.regs).toNat
    let rows := dataVATraceV3 (eventDelta s final)
    let recovered := rows.map fun row => (BitVec.ofNat 64 (row.1.getD 0) - start).toNat
    recovered = ((List.range' 0 16).filter (fun i : Nat => Mask.active mask 8 i)).take rows.length ∧
      ∀ j ∈ recovered, j < 16 ∧ ∀ i : Nat, i ≤ j → (i ∈ recovered ↔ Mask.active mask 8 i = true) := by
  intro mask start rows recovered
  have tr := (gb10_ld1bBr_mask_bound H matched aligned view host wb hit ok x encoded).2
  rw [gb10_sve_length matched] at tr
  let p := fun i : Nat => Mask.active mask 8 i
  let enabled := (List.range' 0 16).filter p
  have pre : enabled.take rows.length <+: enabled := List.take_prefix _ _
  have eq : recovered = enabled.take rows.length := by
    refine sve_recover_lanes (Bytes.base x.rn s.regs) (offset x.rm s.regs).toNat
      (wr := false) ?_ tr
    intro i hi
    have lt : i < 16 := by simpa using (List.mem_filter.mp (pre.mem hi)).1
    omega
  refine ⟨eq,?_⟩
  rw [eq]
  intro j hj
  have lt : j < 16 := by simpa using (List.mem_filter.mp (pre.mem hj)).1
  refine ⟨lt,fun i hi => ⟨fun h => (List.mem_filter.mp (pre.mem h)).2,?_⟩⟩
  intro on
  have mem : i ∈ enabled := List.mem_filter.mpr ⟨by simpa using Nat.lt_of_le_of_lt hi lt,on⟩
  have sorted : enabled.Pairwise (· < ·) := sve_byte_order 16 p
  obtain ⟨tail,cut⟩ := pre
  rw [← cut] at mem sorted
  rcases List.mem_append.mp mem with h | h
  · exact h
  · exact (Nat.not_lt_of_ge hi ((List.pairwise_append.mp sorted).2.2 _ hj _ h)).elim

end IsaWitness.Chip.GB10
end
