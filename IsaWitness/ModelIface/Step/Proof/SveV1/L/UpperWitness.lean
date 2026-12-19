/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.Interface.Discharge
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.L3A.MappedCore

@[expose] public noncomputable section
namespace IsaWitness.Std.SveV1.UpperWitness
/- This example isolates exception entry. It does not assume an LD1B fetch or a cycle. -/
open IsaWitness.Std
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

def draw : Oracle := fun l p => match p with
  | .bool => true
  | p => (vheWitness (-1)).choiceState.1 l p

def sample : State :=
  let s : State := vheWitness (-1)
  let z : Regs :=
    { s.regs with bank_BitVec_64 := s.regs.bank_BitVec_64.set .CPTR_EL3 256
                  _P := Vector.replicate 16 1
                  _Z := Vector.replicate 32 ((1#2048 <<< 128) ||| 7#2048) }
  { s with regs := z, choiceState := (draw, s.choiceState.2) }

def value {α} (m : SailM α) : Option α :=
  match m sample with | .ok a _ => some a | _ => none
open IsaWitness.Chip IsaWitness.Chip.GB10
theorem matched : MatchesChipFull gb10 sample.regs := by
  refine ⟨witnessPe, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro b h
    change some _ = some b at h
    cases h
    unfold RegisterBits.holds
    decide +kernel
  · intro b h
    change some _ = some b at h
    cases h
    unfold RegisterBits.holds
    decide +kernel
  · intro f v h
    have bound : Sail.Int.toNatChecked (num_of_Feature f) < 259 := by
      cases f <;> decide
    have inv : Feature_of_num (Sail.Int.toNatChecked (num_of_Feature f)) = f := by
      cases f <;> rfl
    change witnessFeatures[Sail.Int.toNatChecked (num_of_Feature f)]! = v
    change witnessCore.implemented f = some v at h
    rw [getElem!_pos witnessFeatures _ bound, witnessFeatures, Vector.getElem_ofFn]
    simp only [inv, h, Option.getD_some]
  · intro n h
    change some 128 = some n at h
    cases h
    decide +kernel
  · intro n h
    change none = some n at h
    cases h

theorem targetEnabled : value (IsSVEEnabled EL2) = some true := by decide +kernel

theorem sourceEnabled : value (IsSVEEnabled EL0) = some true := by decide +kernel

theorem lowerEnabled : value (IsFPEnabled EL0) = some true := by decide +kernel

theorem vectorLength : value (CurrentVL_read ()) = some 128 := by decide +kernel

def resultZ : Option (BitVec 2048) :=
  match MaybeZeroSVEUppers EL2 sample with | .ok _ t => some t.regs._Z[0] | _ => none

theorem sourceEL : sample.regs.PSTATE.EL = EL0 := by decide +kernel

theorem original : sample.regs._Z[0] ≠ 7 := by decide +kernel

theorem cleared : resultZ = some 7 := by decide +kernel

theorem changed : ∃ t, MaybeZeroSVEUppers EL2 sample = .ok () t ∧
    t.regs._Z ≠ sample.regs._Z := by
  have h := cleared
  unfold resultZ at h
  cases run : MaybeZeroSVEUppers EL2 sample with
  | error e t => simp [run] at h
  | ok a t =>
    cases a
    rw [run] at h
    refine ⟨t, rfl, fun e => original ?_⟩
    rw [← e]
    exact Option.some.inj h

end IsaWitness.Std.SveV1.UpperWitness
