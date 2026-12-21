/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.ChainBacked
public import IsaWitness.Release.Instruction.Atomic.Synthetic.Layout

@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open IsaWitness.Std.Leak IsaWitness.Std.UserView IsaWitness.Std.Release
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped
open IsaWitness.ModelIface.Arch.L3A.Chain
namespace IsaWitness.Release.Instruction.Atomic.Synthetic
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1700000

private theorem pendingRam (x : Nat) (h : x < 0x4000 ∨ (0x20000 ≤ x ∧ x < 0x21000)) :
    BackedRam pending x := by
  unfold BackedRam
  rw [pendingMemory]
  exact backed x h

theorem pendingBacked : DataMemoryBacked pending := by
  refine IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.ChainBacked.dataMemoryBacked_of_chain pending tbM tbM 0x20000 ?_ ?_ ?_ (by decide)
    ?_ ?_ (by decide) ?_ ?_
  · exact fun va => (pendingLayout va).1
  · exact fun va c h => .inr ((pendingLayout va).2 c h)
  · intro l hl; unfold tbM; omega
  · intro l hl i hi; apply pendingRam; unfold tbM; omega
  · intro i hi; apply pendingRam; omega
  · intro l hl; unfold tbM; omega
  · intro k; rfl

end IsaWitness.Release.Instruction.Atomic.Synthetic
