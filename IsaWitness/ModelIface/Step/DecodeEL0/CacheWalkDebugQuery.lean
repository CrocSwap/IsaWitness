/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.DecodeEL0.CacheWalkHaltQuery
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.TopFull
public import IsaWitness.ModelIface.Step.Agreement.Internal.CycleReads
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleAssembly
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemPhaseFrame
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Run
public import IsaWitness.ModelIface.Step.Shims
variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Kit.Core.ObservationFrame IsaWitness.Std.Kit.Tools.NoUser
namespace IsaWitness.Std.UserView.Decode.CacheQuery
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option Elab.async false
source_projection_frame debugRegs : AArch64_GenerateDebugExceptions () using SystemPhase.regsOf
source_no_user debugNoUser : AArch64_GenerateDebugExceptions ()

theorem checkDebug_off (base : State) (off : Debug.Off base) (va : BitVec 64)
    (acc : AccessDescriptor) (size : Int) (nv : (acc.acctype == .AccessType_NV2) = false) :
    Reads base (fun f => f.statuscode = .Fault_None ∧ f.access = acc)
        (AArch64_CheckDebug va acc size) :=
      by
  unfold AArch64_CheckDebug
  refine bindQ (ofFrameOk (FrameOk.bind (FrameOk.occ _) (fun _ => FrameOk.undefBvAt _ _)))
      (fun _ _ => ?_)
  refine bindQ (ofFrameOk (FrameOk.bind (FrameOk.occ _) (fun _ => FrameOk.undefSS _)))
      (fun _ _ => ?_)
  refine bindQ (ofRegsQ (noFault1_q acc base)) (fun fault hf => ?_)
  refine bindQ (ofFrameOk (FrameOk.bind (FrameOk.occ _) (fun _ => FrameOk.undefBool _)))
      (fun _ _ => ?_)
  refine bindQ (p := fun v => v = false) ?_ (fun gen hg => ?_)
  · simp only [nv, Bool.false_eq_true, ↓reduceIte]
    refine bindQ (a := AArch64_GenerateDebugExceptions ()) (fromFrame debugRegs debugNoUser)
        (fun on _ => ?_)
    cases on <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact pureQ false rfl
    · refine bindQ (regQ base Register.MDSCR_EL1) (fun r hr => ?_)
      apply pureQ
      rw [hr, off.mdscr.2]
      rfl
  · refine bindQ (halt_is_off base off) (fun halt hh => ?_)
    subst gen; subst halt
    exact pureQ fault hf

end IsaWitness.Std.UserView.Decode.CacheQuery
end
