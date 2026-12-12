/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.QueryProjection
public import IsaWitness.Std.Cycle.Proof.SystemTrapProjection
public import IsaWitness.Std.Model.SimdAccess
import IsaWitness.Std.UserView.Decode.Forms.Internal.PacEntry
import IsaWitness.Std.Cycle.Proof.S3El3TrapsGap
import IsaWitness.Std.Cycle.Proof.S3ExcCallsSveSme
import all IsaWitness.Std.Cycle.Proof.S3ExcCalls
import all IsaWitness.Std.Arch.Exception.Internal.EntryLiveness
import all IsaWitness.Std.UserView.Decode.Handoff.Internal.BtiEntryCtx
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
open IsaWitness.Std.Exception IsaWitness.Std.Exception.Drive IsaWitness.Std.Regime IsaWitness.Std.UserView.Decode
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

theorem pacTrapEL3_projection {W : Footprint} {sX t : State} (h : ExecInvP W sX t)
    (h3 : SimdAccess.hasEL3 t.regs = true) :
    ∃ out, TrapPACUse EL3 t = .error (.User (.Error_ExceptionTaken ())) out ∧
      CycleEpilogueReady out ∧ projRegs out = projRegs sX := by
  have hw := (execInv_iff.1 (execInvW_iff.1 h.1).1).1
  have user := hw.1.1.user
  have av := (SimdAccess.haveEL3_eq t.regs user.noAArch32Above).trans h3
  obtain ⟨phase, ⟨sync, enc⟩, _, _, _, _⟩ := execW_iff.1 hw
  obtain ⟨_, before, ⟨rec, hk, np, rfl⟩, same, route⟩ :=
    pacTrap_handoff EL3 t user.el0 (by decide) av
  have live : EntryLivenessKind rec.exceptype := by
    rw [hk]; exact (entryLivenessKind_iff _).2 (by simp)
  have on2 : EL3 = EL2 → (el2Enabled t).1 = true := by intro e; cases e
  obtain ⟨out, taken, ep, _⟩ := takeException_taken_any EL3 (.inr (.inr rfl)) rec t.regs._PC 0 t before
    phase sync (by rw [thisInstrA64_iff.1 enc]; intro e; cases e) same av on2
    ((entryLivenessKindExt_iff _).2 (.inl live)) np
  have proj := (faultingPC_projection phase sync same (.inr (.inr rfl)) av on2 taken).2.2.2.1
  exact ⟨out, route.trans taken, ep, proj.trans (projRegs_of_execInvP h)⟩

end
end IsaWitness.Std.Cycle.Proof
