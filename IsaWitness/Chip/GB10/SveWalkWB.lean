/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.Sve.S3TransferTrace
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

/-- Updating SEE and consuming draws preserves the host regime and
the page-table condition on data accesses. -/
public theorem sve_walk_wb {s u : State} {see : Int}
    (hb : DataMemoryBacked s) (hr : u.regs = Register.SEE.set see s.regs) (hm : u.mem = s.mem)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20)
    (wb : Leak.WBMap s) :
    Translate.runVal (TranslationRegime EL0) u = some .Regime_EL20 ∧ Leak.WBMap u := by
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
  have cfg (va : BitVec 64) : Translate.cfgAt u va = Translate.cfgAt s va :=
    ArchFacts.cfgAtControlLocal _ _ va (ag (by decide +kernel))
  constructor
  · obtain ⟨c,hc⟩ := Option.isSome_iff_exists.mp (hb.cfg 0#64)
    obtain ⟨_,facts⟩ := Translate.Proof.cfgAt_facts ((cfg 0#64).trans hc)
    obtain ⟨_,old⟩ := Translate.Proof.cfgAt_facts hc
    exact facts.regime.trans (old.regime.symm.trans host)
  · intro va c hc
    have phys : Translate.memOf u = Translate.memOf s := by unfold Translate.memOf; rw [hm]
    rw [phys]
    exact wb va c ((cfg va).symm.trans hc)

end IsaWitness.Chip.GB10
