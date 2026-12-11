/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.SysSelectorPartition
import all IsaWitness.Chip.GB10.SysSelectorPartition
import all IsaWitness.Chip.GB10.SysUnallocatedOutcome
import all IsaWitness.Chip.GB10.SystemTrapPhaseFrame
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.UserView.Decode.Forms.Internal.SysInstructionKeys
import all IsaWitness.Std.UserView.Decode.Forms.Internal.SysUndefinedKeys
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.UnallocatedSystemWrite

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.Forms.System
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 16000

private theorem sysUndefinedRaw (x : Sys.Fields) (s : State)
    (selected : (x.op1, x.crn, x.crm, x.op2) ∈ sysEl0UndefinedKeys) (phase : CycleExecReady s) :
    NoME (Sys.execute x) s ∧ NoSee (Sys.execute x s) := by
  have ran := sysExecute_undefined_of_key x s selected ((cycleExecReady_iff s).1 phase).1.user.el0
  refine ⟨noME_iff.2 ?_, ?_⟩
  · intro error t result
    rw [ran] at result
    cases result
    exact ⟨_, rfl⟩
  · rw [ran]
    trivial

private theorem sysUnallocatedRaw (x : Sys.Fields) (s : State)
    (unallocated : (x.op1, x.crn, x.crm, x.op2) ∉ sysAllocatedKeys)
    (phase : CycleExecReady s) (shape : VheWitnessShape s) :
    NoME (Sys.execute x) s ∧ NoSee (Sys.execute x s) := by
  have user := ((cycleExecReady_iff s).1 phase).1.user
  have dispatch := sysExecute_unallocated x s unallocated
  by_cases reserved : x.crn = 11#4 ∨ x.crn = 15#4
  · have ran := dispatch.trans (sysReserved _ _ _ _ _ s user shape reserved)
    refine ⟨noME_iff.2 ?_, ?_⟩
    · intro error t result
      rw [ran] at result
      cases result
      exact ⟨_, rfl⟩
    · rw [ran]
      trivial
  · have ran := dispatch.trans (unallocatedSysRegWrite_el0 _ _ _ _ _ _ s user
      (fun h => reserved (.inl h)) (fun h => reserved (.inr h)))
    refine ⟨noME_iff.2 ?_, ?_⟩
    · intro error t result
      rw [ran] at result
      cases result
      exact ⟨_, rfl⟩
    · rw [ran]
      trivial

/-- The actual SYS decoder is model-error-free for every unallocated selector and every
allocated selector whose EL0 behavior immediately raises Undefined. -/
theorem gb10_sys_default_noME {real : Type} [SailReal real] (x : Sys.Fields) (s : State)
    (ready : UserReady Sys.form s) (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs)
    (shape : VheWitnessShape s)
    (selected : (x.op1, x.crn, x.crm, x.op2) ∉ sysAllocatedKeys ∨
      (x.op1, x.crn, x.crm, x.op2) ∈ sysEl0UndefinedKeys) :
    NoME (__DecodeExecute (real := real) .__A64 (Sys.encode x)) s := by
  apply gb10_sys_noME_of_execute x s ready ((cycleExecReady_iff s).1 phase).1.off latch shape.hardware.full
  rcases selected with unallocated | undefined
  · exact sysUnallocatedRaw x _ unallocated (cycleExecReady_see s Sys.form.seeIndex phase) (vheShape_sysSee s shape)
  · exact sysUndefinedRaw x _ undefined (cycleExecReady_see s Sys.form.seeIndex phase)

end IsaWitness.Chip.GB10
end
