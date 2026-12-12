/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.S3MemStateFacts
public import IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Proof.S3Exact
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.Model.UserView.LocAlg
import all IsaWitness.Std.Base.Schema.Defs
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

/-- SEE does not affect the synchronous entry controls or kernel configuration. -/
public theorem sve_see_profile {s : State} {r : Regs} {see : Int}
    (inv : ExecInvW [] s s) (hr : r = Register.SEE.set see s.regs) :
    CycleSynchronousEntryConfig r ∧ KernelMaintainedCfg r := by
  have f : Footprint.Frames [.bInt .SEE] (Register.SEE.set see) := by
    intro r
    simp only [Footprint.restore,List.foldl,Loc.copy,Register.SEE,Regs.ref_Int]
    congr 1
    funext k
    by_cases h : k = .SEE <;> simp [h]
  have ag {ls : List Loc} (d : ∀ k ∈ ls, ∀ l ∈ ([.bInt .SEE] : Footprint), LocAlg.overlap k l = false) :
      Agree ls s.regs r := by
    rw [hr]
    exact fun k hk => LocAlg.agreeAt_symm (LocAlg.frames_unchanged f (d k hk) s.regs)
  obtain ⟨_,frame,kmc,_⟩ := inv.1.1
  refine ⟨?_,kmc_of_agree (ag (by decide +kernel)) kmc⟩
  rw [hr]
  exact (execFrame_frames_disjoint _ _ f (by decide +kernel) _ frame).1

end IsaWitness.Chip.GB10
