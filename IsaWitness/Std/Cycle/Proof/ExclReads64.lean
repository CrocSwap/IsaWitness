/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.ExclAccessCall
public import IsaWitness.Std.Cycle.Proof.ExclPairSuccess
import all IsaWitness.Std.Cycle.Proof.S3GapReadArgsClose
import all IsaWitness.Std.Cycle.Proof.S3GapReadArgs
import all IsaWitness.Std.Cycle.Proof.S3CensusDefectScope
import all IsaWitness.Std.Cycle.Proof.S3CensusExclPair
import all IsaWitness.Std.Cycle.Proof.AccessOrdering
import all IsaWitness.Std.Cycle.Proof.EntryCycle387
import all IsaWitness.Std.Cycle.Proof.S3MemPremises
import all IsaWitness.Std.Cycle.Proof.S3TakenQ
import all IsaWitness.Std.Cycle.Proof.S3WithWriteV2
import all IsaWitness.Std.Cycle.Proof.S3ScopedV2
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Kit.RunOutcome.Internal.ProgRun
import all IsaWitness.Std.Base.Schema.Defs
import all IsaWitness.Std.Kit.LoadStore.Single
import all IsaWitness.Std.Kit.LoadStore.Single.Defs
import all IsaWitness.Std.Kit.Memory.Defs.ExclPairLoad

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.LdstKit
open IsaWitness.Std.Forms.AddSubShift
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section
variable {W : Footprint} {x : State}

theorem setX_returns (rt : BitVec 5) (d : BitVec 64) {p : Prog} (h : p.Returns) :
    (setX rt d p).Returns := by
  intro s
  rw [setX, Prog.run_setRegs]
  exact h _

private theorem readArgs8 (ctx : GapCtx W x) {s : State} (hi : ExecInvW W x s)
    {va : BitVec 64} {a : AccessDescriptor} (ex : a.exclusive = true)
    (hq : ErrorCallQ s (.mem (.read va 8 a))) : MemReadPremise s va 8 a := by
  obtain ⟨_, _, _, _, _, _, _, H, reach⟩ := ctx.reach
  have back := (reachExec_execInv H reach).2.1
  have mem := memPremises_reachExec H reach H.memCfg
  have q : PartTakenQ s (.mem (.read va 8 a)) := hq.scope
  exact memReadPremise_exclusive back mem hi (readQ_of q) ex

/-- The second read is after the first GPR update. Retain the weak invariant,
then use translation at the adjacent lane in the memory left by the first read. -/
theorem AccessExit.exclReads64 (ctx : GapCtx W x) (hd : W.Pairwise Exception.Disj)
    (hw : ∀ i, Loc.gpr i ∈ W) (reads : ErrorCalls W [.read] x @PartTakenTerm)
    (rt rt2 : BitVec 5) (addr : BitVec 64) (a : AccessDescriptor)
    (gpr : a.acctype = .AccessType_GPR) (ex : a.exclusive = true) (al : IsAligned__1 addr 16 = true)
    {p : Prog} (hp : p.Returns) :
    AccessExit W x (.call (fun _ => .mem (.read (Sail.BitVec.addInt addr 0) 8 a)) fun v =>
      setX rt v (.call (fun _ => .mem (.read (Sail.BitVec.addInt addr 8) 8 a)) fun w =>
        setX rt2 w p)) := by
  rw [show Sail.BitVec.addInt addr 0 = addr by simp [Sail.BitVec.addInt]]
  refine callWith (fun t q hi => (reads _ t (by exact List.mem_singleton_self _) hi q).1
    (fun h => h)) ?_
  intro s q hi v t hr ht G hg hgt z
  let u := {t with regs := writeX64 rt v t.regs}
  have hu : ExecInvW W x u := execInvW_writeX ht.1 hd hw rt v
  have q2 : ErrorCallQ u (.mem (.read (Sail.BitVec.addInt addr 8) 8 a)) :=
    hg.1 u ⟨t, hgt, rfl⟩
  have h1 := readArgs8 ctx hi.1 ex q
  have h2 := readArgs8 ctx hu ex q2
  obtain ⟨w,y,ok⟩ := exclPairSuccess (execInv_iff.1 (execInvW_iff.1 hi.1).1).1
    (execInv_iff.1 (execInvW_iff.1 hu).1).1 h1 h2 gpr ex al hr rfl
  change (Call.mem (.read (Sail.BitVec.addInt addr 8) 8 a)).run u = .ok w y at ok
  rw [setX, Prog.run_setRegs, Prog.run_call]
  dsimp only [u] at ok
  rw [ok]
  obtain ⟨final, ret⟩ := setX_returns rt2 w hp y
  simp [ret]

end
end IsaWitness.Std.Cycle.Proof
