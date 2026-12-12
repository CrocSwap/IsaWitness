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
import all IsaWitness.Std.Cycle.Proof.S3ReachExecInv
import all IsaWitness.Std.Cycle.Proof.S3MemStateFacts
import all IsaWitness.Std.Kit.LoadStore.BigEndian
import all IsaWitness.Std.Kit.Translate.Internal.Equiv
import all IsaWitness.Std.Cycle.DataMemory

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

/-- The decoder may change SEE and consume draws before the first byte.
All memory premises for an SVE walk transfer from the entry state. -/
public theorem sve_walk_frame {s u : State} {see : Int}
    (hb : DataMemoryBacked s) (h : Mem.Store.MemPremises s) (i : ExecInvW [] s s)
    (hr : u.regs = Register.SEE.set see s.regs) (hm : u.mem = s.mem) (phase : CycleExecReady u) :
    DataMemoryBacked u ∧ Mem.Store.MemPremises u ∧ ExecInvW [] u u := by
  have f : Footprint.Frames [.bInt .SEE] (Register.SEE.set see) := by
    intro r
    simp only [Footprint.restore,List.foldl,Loc.copy,Register.SEE,Regs.ref_Int]
    congr 1
    funext k
    by_cases h : k = .SEE <;> simp [h]
  have ag {ls : List Loc} (d : ∀ k ∈ ls, ∀ l ∈ ([.bInt .SEE] : Footprint), LocAlg.overlap k l = false) :
      Agree ls s.regs u.regs := by
    rw [hr]
    exact fun k hk => LocAlg.agreeAt_symm (LocAlg.frames_unchanged f (d k hk) s.regs)
  obtain ⟨h1,h2,h3,h4,_⟩ := i.1.1
  have inv : ExecInvW [] u u := by
    refine execInvW_start [] u phase ?_ (kmc_of_agree (ag (by decide +kernel)) h3) ?_
    · rw [hr]
      exact execFrame_frames_disjoint _ _ f (by decide +kernel) _ h2
    · rw [hr]; exact h4
  have cfg (va : BitVec 64) : Translate.cfgAt u va = Translate.cfgAt s va :=
    ArchFacts.cfgAtControlLocal _ _ va (ag (by decide +kernel))
  have r := phase.1.user
  have prev := h1.1.user
  refine ⟨?_,?_,inv⟩
  · have phys : Translate.memOf u = Translate.memOf s := by unfold Translate.memOf; rw [hm]
    refine ⟨fun va => (cfg va).symm ▸ hb.cfg va, ?_, ?_, ?_, ?_⟩
    · intro va c hc
      have h := hb.walkBacked va c ((cfg va).symm.trans hc)
      simpa only [phys,BackedRam,hm] using h
    · intro va c hc
      have h := hb.pageBacked va c ((cfg va).symm.trans hc)
      simpa only [phys,BackedRam,hm] using h
    · intro va c hc a hf hw alt ha pa attrs ng gp ho va2 c2 hc2
      rw [phys] at ha ⊢
      exact hb.tablesProtected va c ((cfg va).symm.trans hc) a hf hw alt ha pa attrs ng gp ho
        va2 c2 ((cfg va2).symm.trans hc2)
    · intro k
      have before := hb.littleEndian k
      unfold Translate.runVal at before ⊢
      rw [bigEndian_run_noNV2 k s prev.el0 prev.aarch64 prev.aa64el0 prev.noAArch32Above h2.1.2.2] at before
      rw [bigEndian_run_noNV2 k u r.el0 r.aarch64 r.aa64el0 r.noAArch32Above inv.1.1.2.1.1.2.2]
      change some (LdstKit.BigEnd.bigEnd0 u.regs) = some false
      rw [hr]
      exact before
  · refine ⟨?_,?_,?_⟩
    · rw [hr]; exact h.lse2
    · rw [hr]; exact h.noMTE2
    · obtain ⟨c,hc⟩ := Option.isSome_iff_exists.mp (hb.cfg 0#64)
      obtain ⟨_,facts⟩ := Translate.Proof.cfgAt_facts ((cfg 0#64).trans hc)
      obtain ⟨_,old⟩ := Translate.Proof.cfgAt_facts hc
      have ha := h.noAlignCheck
      rw [alignmentEnforced_of_regime prev.el0 prev.noAArch32Above old.v1 old.regime] at ha
      rw [alignmentEnforced_of_regime r.el0 r.noAArch32Above facts.v1 facts.regime,hr]
      exact ha

end IsaWitness.Chip.GB10
