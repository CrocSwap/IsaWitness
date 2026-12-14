/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.L6.L5A.PrefixMult
public import IsaWitness.Release.L6.L5A.PrefixLane

@[expose] public noncomputable section
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.SimdStructure
open IsaWitness.Cycle.Proof.L6.L5A (structureTargets targetReg formsStructureLoads)
namespace IsaWitness.Release.L6.L5A.Prefix
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1600000

/-- All structure loads, including both BTI cases of each instruction. -/
theorem allChecked {f : Form} (hf : f ∈ formsStructureLoads) : CheckedForm f := by
  simp only [formsStructureLoads, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkLd1
  · exact checkLd1MultiplePost
  · exact checkLd2
  · exact checkLd2MultiplePost
  · exact checkLd3
  · exact checkLd3MultiplePost
  · exact checkLd4
  · exact checkLd4MultiplePost
  · exact checkLd1Lane
  · exact checkLd1LanePost
  · exact checkLd1Replicate
  · exact checkLd1ReplicatePost
  · exact checkLd2Lane
  · exact checkLd2LanePost
  · exact checkLd2Replicate
  · exact checkLd2ReplicatePost
  · exact checkLd3Lane
  · exact checkLd3LanePost
  · exact checkLd3Replicate
  · exact checkLd3ReplicatePost
  · exact checkLd4Lane
  · exact checkLd4LanePost
  · exact checkLd4Replicate
  · exact checkLd4ReplicatePost

end IsaWitness.Release.L6.L5A.Prefix
