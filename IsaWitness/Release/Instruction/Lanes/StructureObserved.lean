/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.UserObserved
public import IsaWitness.Cycle.Export.UserSimdStructL5A
public import IsaWitness.ModelIface.Step.Export.UserObserved

@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Exception.SvcDecode
open IsaWitness.Cycle.Proof.User.Lanes
namespace IsaWitness.Release.Instruction.Lanes
set_option autoImplicit false

variable [IsaWitness.ModelIface.Step.StepFacts]
  {real : Type} [SailReal real] {canon inv : InventoryWitnesses} {s t : State}
  {c : Translate.Cfg} {acc : AccessDescriptor}

/-- The schedule uses the word selected by the cycle's own draws, including repeated targets. -/
theorem observed_schedule (H : S3HypFullG canon inv s c acc) (h : StructureEntry real inv s t) :
    ∃ w, cycleA64Word s = some w ∧
      (∃ prior i rest, structureTargets w = prior ++ i :: rest ∧
        LaneAgree prior (projRegs s) (projRegs t)) ∧
      (let rt := targetReg (w.extractLsb' 0 5)
       if w.getLsbD 24 then
         LaneAgree [rt, rotateRegister rt 1, rotateRegister rt 2] (projRegs s) (projRegs t)
       else
         LaneAgree [rt, rotateRegister rt 1, rotateRegister rt 2, rotateRegister rt 3]
           (projRegs s) (projRegs t)) := by
  apply h.wordBound_of_reach
  intro f x dr w reach
  exact IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.UserObserved.word_of_reach H.ready.aarch64 H.hnoReset H.ready.cfg.debugOff
    H.ready.cfg.cycleReady.edesrZero reach

/-- The changed target precedes the fault in the same observed schedule. The failing read
preserves the changed vector, so the difference was present before that read. -/
theorem changed_before_fault (H : S3HypFullG canon inv s c acc) (h : StructureEntry real inv s t)
    {j : Fin 32} (change : (projRegs t).vlow j ≠ (projRegs s).vlow j) :
    ∃ w, cycleA64Word s = some w ∧
      ∃ prior i rest, structureTargets w = prior ++ i :: rest ∧
        j ∈ prior ∧ prior ≠ [] ∧ 2 ≤ (structureTargets w).length ∧
        ∃ (r u : State) (va : BitVec 64) (n : Nat) (a : AccessDescriptor),
          Mem_read va n a r = .error (.User (.Error_ExceptionTaken ())) u ∧
          SyncEnd u t ∧ projRegs t = projRegs r ∧ (projRegs r).vlow j ≠ (projRegs s).vlow j := by
  obtain ⟨_, _, f, x, dr, w, _, u, _, _, reach, _, _, _, _, sync, same,
    pre, i, rest, eq, agree, _, r, va, n, a, fault, kept⟩ := h
  have obs := IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.UserObserved.word_of_reach H.ready.aarch64 H.hnoReset H.ready.cfg.debugOff
    H.ready.cfg.cycleReady.edesrZero reach
  have mem := agree.changed_mem (j := j) (by rw [← same]; exact change)
  have pos := List.length_pos_of_mem mem
  refine ⟨w, obs, pre, i, rest, eq, mem, List.ne_nil_of_mem mem, ?_,
    r, u, va, n, a, fault, sync, same.trans kept, ?_⟩
  · rw [eq, List.length_append, List.length_cons]; omega
  · rw [← kept, ← same]; exact change

end IsaWitness.Release.Instruction.Lanes
