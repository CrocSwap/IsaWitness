/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3UndefinedElrV
public import IsaWitness.Std.Release.Premises.EntryReturn
public import IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

/-- The handler saves exactly the projected registers of the state at the raise. -/
public theorem undefined_projection {sX u : State} (ready : ExecW sX u)
    (enc : __InstrEnc) (w : BitVec 32) (e : exception)
    (hu : (IsUNDEFINED e || IsUNPREDICTABLE e) = true) :
    ∃ t, execHandler enc w e u = .error (.User (.Error_ExceptionTaken ())) t ∧
      ExceptionOutcomeFrom [] .undefined u t ∧ projRegs t = projRegs u := by
  obtain ⟨t, hh, he, _, _, hr, hv⟩ :=
    undefined_entryV2ElrV u ready.1 ready.2.1.1 ready.2.2.1 enc w e hu
  have hs := ((cycleExecReady_iff u).1 ready.1).1.user
  exact ⟨t, hh, he, Release.projRegs_of_retryEntry hs.el0 hs.aarch64 he rfl hv hr⟩

end IsaWitness.Std.Cycle.Proof

