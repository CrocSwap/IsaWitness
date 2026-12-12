/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Chip.GB10.SveFetchRegisters
import all IsaWitness.Std.Forms.Sve.Bytes.Base
public import IsaWitness.Chip.GB10.SveFetchWB
public import IsaWitness.Chip.GB10.SveSuccessEvents
public import IsaWitness.Chip.GB10.Ld1bBrObservedLane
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

theorem sve_byte_lane_injective (base : BitVec 64) (off : Int) {i j : Nat}
    (hi : i < 256) (hj : j < 256)
    (eq : (Sail.BitVec.addInt base ((off + i) * 1)).toNat =
      (Sail.BitVec.addInt base ((off + j) * 1)).toNat) : i = j := by
  have small (x : Nat) (hx : x < 256) : (BitVec.ofInt 64 x).toNat = x := by
    rw [BitVec.toNat_ofInt,Int.emod_eq_of_lt (by omega) (by exact_mod_cast (show x < 2 ^ 64 by omega))]
    rfl
  simp only [Int.mul_one,Sail.BitVec.addInt,BitVec.ofInt_add,← BitVec.add_assoc,BitVec.toNat_add,
    small i hi,small j hj] at eq
  omega

theorem gb10_ld1bBr_unique_lane {real : Type} [SailReal real]
    {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (hit : w &&& ld1bBr.mask = ld1bBr.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    {row : Option Nat × Nat × Bool}
    (seen : row ∈ dataVATraceV3 (eventDelta s final)) :
    ∃ x : Fields, encode x = w ∧
      let n := Sail.Int.toNatChecked (Int.ediv (lengthAt s.regs).toNat 8)
      let mask := pValue (pg x) n s.regs
      let a := (Bytes.base x.rn s.regs,offset x.rm s.regs)
      ∃ j : Nat, j < n ∧ Mask.active mask 8 j = true ∧
        row = (some (address a j).toNat,1,false) ∧
        ∀ k : Nat, k < n → row.1 = some (address a k).toNat → k = j := by
  obtain ⟨x,word,j,hj,act,rfl⟩ :=
    gb10_ld1bBr_observed_lane H matched aligned view host wb hit ok seen
  refine ⟨x,word,j,hj,act,rfl,?_⟩
  intro k hk eq
  rw [gb10_sve_length matched] at hk hj
  change k < 16 at hk
  change j < 16 at hj
  exact sve_byte_lane_injective (Bytes.base x.rn s.regs) (offset x.rm s.regs).toNat
    (i := k) (j := j) (by omega) (by omega) (Option.some.inj eq).symm

end IsaWitness.Chip.GB10
end
