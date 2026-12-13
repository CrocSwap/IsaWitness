/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.DecodeEL0.CacheWalkQueries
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
source_projection_frame haltingRegs : HaltingAllowed () using SystemPhase.regsOf
source_no_user haltingNoUser : HaltingAllowed ()

theorem halt_is_off (base : State) (off : Debug.Off base) :
    Reads base (fun v => v = false) (HaltOnBreakpointOrWatchpoint ()) := by
  obtain ⟨w, probe, hde, _⟩ := off.noHalt.edscr
  obtain ⟨_, wEq, _⟩ := probe base ⟨rfl, rfl, rfl, rfl⟩
  rw [Exception.edscr_read_run] at wEq
  have hde' : _get_EDSCR_Type_HDE (Exception.edscrB base.regs) = 0#1 :=
    (EStateM.Result.ok.inj wEq).1.symm ▸ hde
  unfold HaltOnBreakpointOrWatchpoint
  refine bindQ (fromFrame (a := HaltingAllowed ()) haltingRegs haltingNoUser) (fun allowed _ => ?_)
  cases allowed <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact pureQ false rfl
  · have rd : Reads base (fun w => w = Exception.edscrB base.regs) (EDSCR_read ()) :=
      fromRun fun s same => ⟨_, s, Exception.edscr_read_run s, rfl, congrArg Exception.edscrB same⟩
    refine bindQ (p := fun b => b = false) ?_ (fun b hb => ?_)
    · refine bindQ rd (fun w hw => ?_)
      apply pureQ
      rw [hw, hde']
      rfl
    · subst b
      exact pureQ false rfl

end IsaWitness.Std.UserView.Decode.CacheQuery
end
