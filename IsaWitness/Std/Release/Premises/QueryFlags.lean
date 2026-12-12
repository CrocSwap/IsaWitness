/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Release.Premises.SavedFlags
import all IsaWitness.Std.Arch.Exception.Internal.EntryReadRuns
import IsaWitness.Std.Model.EndOfDecode

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.Kit.StepRuntime
namespace IsaWitness.Std.Exception
set_option autoImplicit false
public section

theorem query_savedFlags (s : State) (hRW : s.regs.PSTATE.nRW = 0#1)
    (h64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (psr : BitVec 64) (hp : Query (GetPSRFromPSTATE .AArch64_NonDebugState 64) s psr) :
    savedFlags psr = s.regs.PSTATE.N +++ (s.regs.PSTATE.Z +++ (s.regs.PSTATE.C +++ s.regs.PSTATE.V)) := by
  have hMode := usingAArch32_run s hRW h64
  simp [Query, GetPSRFromPSTATE, bind, EStateM.bind, pure_apply, PreSail.readReg_apply, hMode, hRW,
    HavePANExt, HaveMTEExt, HaveGCS, HaveDITExt, HaveUAOExt, HaveFeatNMI, HaveSSBSExt, HaveBTIExt,
    sail_ite_apply, factor_ok_ite, ArmFull.assert, PreSail.assert] at hp
  subst psr
  simp only [Sail.BitVec.update, Sail.BitVec.updateSubrange]
  repeat' first
    | rw [savedFlags_set]
    | (rw [savedFlags_cond]; case h => decide)
    | (rw [savedFlags_update]; case h => decide)

end
end IsaWitness.Std.Exception
