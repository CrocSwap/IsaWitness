/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.CntbRegistryReady
import all IsaWitness.Chip.GB10.CntbRegistryReady
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Proof.S3Exact
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.Model.UserView.LocAlg

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Chip.GB10.S3StoreOkSat
namespace IsaWitness.Chip.GB10.CntbRegistry
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

private def fp : Footprint := [.bBitVec_64 .CPTR_EL3,.bBitVec_64 .CPTR_EL2]

private def enable (base : Regs) : Regs :=
  let r := Register.CPTR_EL3.set (_update_CPTR_EL3_Type_EZ (Register.CPTR_EL3.get base) 1#1) base
  Register.CPTR_EL2.set (_update_CPTR_EL2_Type_ZEN (Register.CPTR_EL2.get r) 3#2) r

private theorem frames : fp.Frames enable := by
  intro r
  cases r
  simp only [fp, enable, Footprint.restore, List.foldl_cons, List.foldl_nil, Loc.copy,
    Register.CPTR_EL2, Register.CPTR_EL3, Regs.ref_BitVec_64]
  congr 1
  funext k
  by_cases h : k = .CPTR_EL2
  · subst k; simp
  by_cases g : k = .CPTR_EL3
  · subst k; simp
  simp [h,g]

private theorem agrees {ls : List Loc}
    (d : ∀ k ∈ ls, ∀ l ∈ fp, LocAlg.overlap k l = false) :
    Agree ls s1.regs start.regs :=
  fun k hk => LocAlg.agreeAt_symm (LocAlg.frames_unchanged frames (d k hk) s1.regs)

public theorem inv (W : Footprint) : ExecInvW W start start := by
  obtain ⟨h1,h2,h3,h4,_⟩ := s1_inv.1.1
  exact execInvW_start W start
    (cycleExecReady_frames_disjoint fp enable frames s1 (by decide +kernel) h1)
    (execFrame_frames_disjoint fp enable frames (by decide +kernel) s1.regs h2)
    (kmc_of_agree (agrees (by decide +kernel)) h3) h4

private theorem same_cfg (va : BitVec 64) : Translate.cfgAt start va = Translate.cfgAt s1 va :=
  ArchFacts.cfgAtControlLocal s1 start va (agrees (by decide +kernel))

end IsaWitness.Chip.GB10.CntbRegistry
