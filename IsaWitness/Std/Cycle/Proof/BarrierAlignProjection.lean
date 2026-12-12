/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.SysAccessProjection
public import IsaWitness.Std.Cycle.Proof.ReadAlignProjection
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryLoadTerminal

/-! # D381/A40 barrier and alignment calls at the start projection

The obligations `RunOK2 Is (fun u => projRegs u = projRegs sX) (ProjEnd sX)` for the remaining concrete calls of the
non-SVC forms:
- `Call.barrier` and `Call.barrierExt` only log an event, so `Is` holds at the result for any `Is` closed under
  unchanged registers, memory and tags (`barrier_runOK2P`, `barrierExt_runOK2P`; pipeline: `ExecInvP W sX` with
  `execInvP_same`);
- `Exc.alignmentAbort va acc` always takes the data abort, and the entry is epilogue-ready at the start projection
  (`alignmentAbort_runOK2P`, via l4-fidelity's `abort_projection_terminal`). -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Mem IsaWitness.Std.Translate.Proof
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- **`Call.barrier`.** -/
theorem barrier_runOK2P {Is Iw E : State → Prop} {s : State}
    (hIs : ∀ t : State, t.regs = s.regs → t.mem = s.mem → t.tags = s.tags → Is t) (b : Barrier) :
    RunOK2 Is Iw E ((Call.barrier b).run s) := by
  simp only [Call.run, PreSail.sail_barrier, PreSail.logEvent, modify, modifyGet,
    MonadStateOf.modifyGet, EStateM.modifyGet]
  exact (runOK2_ok () _).2 (hIs _ rfl rfl rfl)

/-- **`Call.barrierExt`.** -/
theorem barrierExt_runOK2P {Is Iw E : State → Prop} {s : State}
    (hIs : ∀ t : State, t.regs = s.regs → t.mem = s.mem → t.tags = s.tags → Is t) (b : Barrier) :
    RunOK2 Is Iw E ((Call.barrierExt b).run s) := by
  simp only [Call.run, PreSail.sail_barrier_ext, PreSail.logEvent, modify, modifyGet,
    MonadStateOf.modifyGet, EStateM.modifyGet]
  exact (runOK2_ok () _).2 (hIs _ rfl rfl rfl)

/-- **`Exc.alignmentAbort`.** -/
theorem alignmentAbort_runOK2P {Is : State → Prop} {sX s : State} (hE : ExecW sX s)
    (hp : projRegs s = projRegs sX) (va : BitVec 64) (acc : AccessDescriptor) (noLs64 : acc.ls64 = false)
    (data : (acc.acctype == .AccessType_IFETCH) = false) :
    RunOK2 Is (fun u => projRegs u = projRegs sX) (ProjEnd sX) ((Exc.alignmentAbort va acc).run s) := by
  obtain ⟨fault, before, recRun, shape, access, frame⟩ := alignmentFault_record acc s noLs64
  have hA := abort_projection_terminal hE data s rfl
  unfold DataAbortEntryWith at hA
  obtain ⟨final, hab, ready, proj⟩ := hA va fault before shape access frame.1
  have hrun : (Exc.alignmentAbort va acc).run s = .error (.User (.Error_ExceptionTaken ())) final := by
    simp only [Exc.run, bind, EStateM.bind, recRun]
    exact hab
  rw [hrun]
  refine (runOK2_user _ final).2 ⟨by simp [AllowedExc, IsExceptionTaken], ?_⟩
  simp only [IsExceptionTaken, ↓reduceIte]
  exact fun _ => ⟨ready, proj.trans hp⟩

/-- The same for the schema call `Call.exc (.alignmentAbort va acc)`. -/
theorem alignmentAbort_call_runOK2P {Is : State → Prop} {sX s : State} (hE : ExecW sX s)
    (hp : projRegs s = projRegs sX) (va : BitVec 64) (acc : AccessDescriptor) (noLs64 : acc.ls64 = false)
    (data : (acc.acctype == .AccessType_IFETCH) = false) :
    RunOK2 Is (fun u => projRegs u = projRegs sX) (ProjEnd sX) ((Call.exc (.alignmentAbort va acc) : Call Unit).run s) :=
  alignmentAbort_runOK2P hE hp va acc noLs64 data

end
end IsaWitness.Std.Cycle.Proof
