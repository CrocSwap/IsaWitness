/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.DecodeEL0.CacheWalkDebugQuery
import IsaWitness.ModelIface.Step.DecodeEL0.CacheWalkDebugQuery
import IsaWitness.ModelIface.Step.DecodeEL0.CacheWalkHaltQuery
import IsaWitness.ModelIface.Step.DecodeEL0.CacheWalkQueries
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemPhaseFrame
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Run
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Draws
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Run
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Draws
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Internal.Props
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Kit.Core.ObservationFrame IsaWitness.Std.Kit.Tools.NoUser
namespace IsaWitness.Std.UserView.Decode.CacheQuery
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option Elab.async false

theorem hdeZero_of_off (base : State) (off : Debug.Off base) :
    _get_EDSCR_Type_HDE (Exception.edscrB base.regs) = 0#1 := by
  obtain ⟨w, probe, hde, _⟩ := off.noHalt.edscr
  obtain ⟨_, wEq, _⟩ := probe base ⟨rfl, rfl, rfl, rfl⟩
  rw [Exception.edscr_read_run] at wEq
  have hde' : _get_EDSCR_Type_HDE (Exception.edscrB base.regs) = 0#1 :=
    (EStateM.Result.ok.inj wEq).1.symm ▸ hde
  exact hde'

theorem halt_of_clearHDE (base : State)
    (hde : _get_EDSCR_Type_HDE (Exception.edscrB base.regs) = 0#1) :
    Reads base (fun v => v = false) (HaltOnBreakpointOrWatchpoint ()) := by
  unfold HaltOnBreakpointOrWatchpoint
  refine bindQ (fromFrame (a := HaltingAllowed ()) haltingRegs haltingNoUser) (fun allowed _ => ?_)
  cases allowed <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact pureQ false rfl
  · have rd : Reads base (fun w => w = Exception.edscrB base.regs) (EDSCR_read ()) :=
      fromRun fun s same => ⟨_, s, Exception.edscr_read_run s, rfl, congrArg Exception.edscrB same⟩
    refine bindQ (p := fun b => b = false) ?_ (fun b hb => ?_)
    · refine bindQ rd (fun w hw => ?_)
      apply pureQ
      rw [hw, hde]
      rfl
    · subst b
      exact pureQ false rfl

theorem checkDebug_of_clearHDE_MDE (base : State)
    (hde : _get_EDSCR_Type_HDE (Exception.edscrB base.regs) = 0#1)
    (mde : _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get base.regs) = 0#1) (va : BitVec 64)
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
      rw [hr, mde]
      rfl
  · refine bindQ (halt_of_clearHDE base hde) (fun halt hh => ?_)
    subst gen; subst halt
    exact pureQ fault hf

end IsaWitness.Std.UserView.Decode.CacheQuery
end
