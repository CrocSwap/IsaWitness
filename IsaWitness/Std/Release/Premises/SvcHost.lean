/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3EsbWiring
public import IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Proof.S3EsbWiring
import all IsaWitness.Std.Cycle.Proof.S3ReachExecInv
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.UserView.Cycle.Internal.CycleExecuteFrames
import all IsaWitness.Std.UserView.UserView.ReleaseSetupFrameDefs
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
namespace IsaWitness.Std.Release
set_option autoImplicit false
public section

/-- A separate host routing condition for the supervisor-call corollary. -/
@[expose] def SvcHost (s : State) : Prop :=
  _get_HCR_EL2_Type_E2H (Register.HCR_EL2.get s.regs) = 1#1 ∧
  _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s.regs) = 1#1

theorem SvcHost.of_hcr {s t : State} (host : SvcHost s)
    (eq : Register.HCR_EL2.get t.regs = Register.HCR_EL2.get s.regs) : SvcHost t := by
  unfold SvcHost; rw [eq]; exact host

theorem SvcHost.reachExec {inv : InventoryWitnesses} {s sF sX : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (host : SvcHost s) (h : S3HypBase inv s c acc) (reach : ReachExec s sF sX drawn w) : SvcHost sX := by
  obtain ⟨s4, h4, hf, hm⟩ := reach
  obtain ⟨_, _, regs, step, _⟩ := fetchInstr_ok_facts inv s c acc h h.hnoReset h.noResidual
    h.hnoIllegal h.syncCfg h.nonSecure s4 drawn h4 _ _ hf
  have stable := setupStable_b64 .HCR_EL2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have he := userMid_stable stable sF .__A64 w step hm
  rw [regs] at he
  exact host.of_hcr (he.trans ((stable.fetch s4 _).trans (s4_b64_eq h h4 .HCR_EL2)))

theorem SvcHost.execInvW {W : Footprint} {sX u : State} (host : SvcHost sX)
    (hw : ∀ l ∈ W, l ∈ s3DataLocs) (inv : ExecInvW W sX u) : SvcHost u := by
  have eq := congrArg (fun r : Regs => r.bank_BitVec_64 .HCR_EL2)
    (agreeAt_of_execInvW inv (fun l hl => s3Data_disj_HCR l (hw l hl)))
  simp [Loc.copy] at eq
  exact host.of_hcr eq

end
end IsaWitness.Std.Release

