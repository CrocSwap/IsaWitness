/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bRegistryGate
public import IsaWitness.Chip.GB10.CntbRegistryMemory
public import IsaWitness.Std.Kit.SimdReg
import all IsaWitness.Std.Kit.SimdReg.Defs
import all IsaWitness.Std.Forms.Sve.Write.Predicate
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Proof.S3Exact
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.Model.UserView.LocAlg
import IsaWitness.Std.UserView.Decode.Outcome.Internal.CycleOutcome
import all IsaWitness.Std.Base.Schema.Defs

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
namespace IsaWitness.Chip.GB10.Ld1bRegistry
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000
@[expose] public section

def regsAt (m : BitVec 16) (b : BitVec 64) (see : Int) (z : Option (BitVec 2048)) (r : Regs) :=
  let r := setup m b r
  Register.SEE.set see (match z with | none => r | some v => SimdReg.updateZ 0 v r)

def locations : Footprint := [.gpr 0,.p 0,.z 0,.bInt .SEE]

theorem setup_frames (m b see z) : locations.Frames (regsAt m b see z) := by
  intro r
  cases z <;>
    simp only [Footprint.restore,locations,List.foldl,Loc.copy,regsAt,setup,
      Forms.Sve.Write.updateP,SimdReg.updateZ,Register.SEE,Regs.ref_Int] <;> congr 1
  all_goals
    first
    | apply Vector.ext; intro n hn; by_cases h : n = 0 <;> simp [h]
    | funext k; by_cases h : k = .SEE <;> simp [h]

variable {u : State}

theorem setup_agrees (m b see z) (hr : u.regs = regsAt m b see z CntbRegistry.start.regs)
    {ls : List Loc} (d : ∀ k ∈ ls, ∀ l ∈ locations, LocAlg.overlap k l = false) :
    Agree ls CntbRegistry.start.regs u.regs := by
  rw [hr]
  exact fun k hk => LocAlg.agreeAt_symm
    (LocAlg.frames_unchanged (setup_frames m b see z) (d k hk) CntbRegistry.start.regs)

theorem inv_setup (m b see z) (hr : u.regs = regsAt m b see z CntbRegistry.start.regs)
    (W : Footprint) : ExecInvW W u u := by
  obtain ⟨h1,h2,h3,h4,_⟩ := (CntbRegistry.inv []).1.1
  have f := setup_frames m b see z
  have next := cycleExecReady_frames_disjoint _ _ f CntbRegistry.start (by decide +kernel) h1
  refine execInvW_start W u (Decode.cycleExecReady_sameRegs hr next) ?_
    (kmc_of_agree (setup_agrees m b see z hr (by decide +kernel)) h3) ?_
  · rw [hr]
    exact execFrame_frames_disjoint _ _ f (by decide +kernel) _ h2
  · rw [hr]
    cases z <;> exact h4

theorem cfg_setup (m b see z) (hr : u.regs = regsAt m b see z CntbRegistry.start.regs)
    (va : BitVec 64) : Translate.cfgAt u va = Translate.cfgAt CntbRegistry.start va :=
  ArchFacts.cfgAtControlLocal _ _ va (setup_agrees m b see z hr (by decide +kernel))

theorem inv (m b) (hr : u.regs = (dispatched m b).regs) (W : Footprint) : ExecInvW W u u :=
  inv_setup m b 1960 none hr W

theorem same_cfg (m b) (hr : u.regs = (dispatched m b).regs) (va : BitVec 64) :
    Translate.cfgAt u va = Translate.cfgAt CntbRegistry.start va :=
  cfg_setup m b 1960 none hr va

end
end IsaWitness.Chip.GB10.Ld1bRegistry
