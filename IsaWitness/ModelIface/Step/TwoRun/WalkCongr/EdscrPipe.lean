/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.WalkCongr.EdscrHdeCore
public import IsaWitness.ModelIface.Arch.Interface.S3Fetch

/-!
# `ModelIface.Step.TwoRun.WalkCongr.EdscrPipe`: the prefix's `pipeReg` write is an `EdscrHdeEq` step

`edscrHdeEq_pipe`: setting `EDSCR.PipeAdv := 1` (after the `MDCCSR` overlay) changes neither
`EDSCR.HDE` nor `EDSCR.STATUS`, so the state before and after are `EdscrHdeEq`.
-/

variable [IsaWitness.ModelIface.Step.StepFacts]
@[expose] public section
open Sail ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.ModelIface.Arch.S3Fetch (pipeReg setReg)
set_option autoImplicit false

namespace IsaWitness.ModelIface.Step.TwoRun.WalkCongr

theorem hde_pipeAdv (a : BitVec 32) (b : BitVec 2) :
    _get_EDSCR_Type_HDE (_update_EDSCR_Type_PipeAdv (Sail.BitVec.updateSubrange a 30 29 b) 1#1) =
      _get_EDSCR_Type_HDE a := by
  ext i hi
  match i, hi with
  | 0, _ =>
    simp (config := {decide := true}) [_get_EDSCR_Type_HDE, _update_EDSCR_Type_PipeAdv,
      Sail.BitVec.extractLsb, Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange',
      BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_shiftLeft]

theorem status_pipeAdv (a : BitVec 32) (b : BitVec 2) :
    _get_EDSCR_Type_STATUS
        (_update_EDSCR_Type_PipeAdv (Sail.BitVec.updateSubrange a 30 29 b) 1#1) =
      _get_EDSCR_Type_STATUS a := by
  ext i hi
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ =>
    simp (config := {decide := true}) [_get_EDSCR_Type_STATUS, _update_EDSCR_Type_PipeAdv,
      Sail.BitVec.extractLsb, Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange',
      BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_shiftLeft]

theorem edscrHdeEq_pipe (s : State) : EdscrHdeEq s (setReg pipeReg () s) := by
  refine ⟨rfl, ?_, ?_⟩
  · show _get_EDSCR_Type_HDE (Register._EDSCR.get s.regs) =
      _get_EDSCR_Type_HDE (_update_EDSCR_Type_PipeAdv (Exception.edscrB s.regs) 1#1)
    unfold Exception.edscrB
    exact (hde_pipeAdv _ _).symm
  · show edscrNonHalted (Register._EDSCR.get s.regs) =
      edscrNonHalted (_update_EDSCR_Type_PipeAdv (Exception.edscrB s.regs) 1#1)
    unfold Exception.edscrB edscrNonHalted
    rw [status_pipeAdv]

end IsaWitness.ModelIface.Step.TwoRun.WalkCongr
