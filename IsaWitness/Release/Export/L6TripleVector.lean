/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.L6StructureLoopSat
public import IsaWitness.Release.Export.L6LaneTripleStartScope
public import IsaWitness.Release.Export.L6SimdStructL5AP5
import IsaWitness.ModelIface.Step.Export.L6ZScope
import IsaWitness.ModelIface.Arch.Export.L6EntryVlow
import IsaWitness.ModelIface.Step.Export.L6Svc
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.L6EntryFlags
import IsaWitness.ModelIface.Step.Export.L6Bti
import IsaWitness.ModelIface.Step.Export.L6SyncEnd
import IsaWitness.ModelIface.Step.Export.S3Undef
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Release.Export.L6Retry
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception IsaWitness.Cycle.Proof.L6
open IsaWitness.Release.L6.L5A IsaWitness.Cycle.Proof.L6.L5D
open IsaWitness.Std.LdstKit IsaWitness.Std.SimdReg
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
namespace IsaWitness.Release.L6.Triple
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 4096

local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := s3V2Leaves_of_remaining
local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  s3V2Facts_of_remaining fullInstance rfl

open IsaWitness.Std.SimdControlFacts

private def Writes (i : Fin 32) (v : BitVec 128) (p : Prog) : Prop :=
  ∀ s : State, ∃ t, p.run s = .ok () t ∧ t.mem = s.mem ∧
    (∃ z, t.regs = updateZ i z s.regs) ∧
    ∀ j, (projRegs t).vlow j = if i = j then v else (projRegs s).vlow j

private theorem control (i v) : ControlClosed (Writes i v) where
  test := by
    intro c p q hp hq s
    change ∃ t, (if c s then p.run else q.run) s = _ ∧ _
    split
    · exact hp s
    · exact hq s
  bump := by
    intro site p hp s
    exact hp (bumpState site s)

private theorem storeLow (i : Fin 32) (v : BitVec 128) (enabled : Bool) :
    Writes i v (storeWith i (fun _ => v) (fun r => if enabled then SimdLength.lengthAt r else 128))
      := by
  intro s
  let z := oracleChoiceSource.chooseAt .bool (nextLabel 514 s) s.choiceState
  let vl := if enabled then SimdLength.lengthAt s.regs else 128
  let t := { bumpState 514 s with
    regs := updateZ i (updatedZValue s.regs._Z[i] v vl z) s.regs }
  have sl : IsaWitness.ModelIface.ModelFacts.Kit.SimdLengthQuery.Facts := inferInstance
  have valid : ValidImplementedVectorLength vl := by
    unfold vl
    split
    · exact sl.roundedLength_valid _ _
    · unfold ValidImplementedVectorLength; decide
  have covers : 128 ≤ vl := by
    simp only [ValidImplementedVectorLength, List.mem_cons, List.not_mem_nil, or_false] at valid
    omega
  refine ⟨t, ?_, rfl, ⟨_,rfl⟩, ?_⟩
  · simp [storeWith, t, z, vl, Prog.run, Undef.run, undefined_bool_at, PreSail.undefined_bool_at,
      PreSail.chooseAt, get, getThe, MonadStateOf.get, pure] <;> rfl
  intro j
  by_cases h : i = j
  · subst j
    simp [projRegs, t, updateZ, updatedZValue_vlow, covers]
  · have ne : i.val ≠ j.val := fun e => h (Fin.ext e)
    simp [projRegs, t, updateZ, h, ne]

theorem writeLow (i : Fin 32) (v : BitVec 128) (s : State) :
    ∃ t, (writeV i (fun _ => v)).run s = .ok () t ∧ t.mem = s.mem ∧
      (∃ z, t.regs = updateZ i z s.regs) ∧
      ∀ j, (projRegs t).vlow j = if i = j then v else (projRegs s).vlow j := by
  have h := control i v
  exact h.test (lengthSetup h true (askEnabled h (storeLow i v)))
    (lengthSetup h false (askEnabled h (storeLow i v))) s

end IsaWitness.Release.L6.Triple
