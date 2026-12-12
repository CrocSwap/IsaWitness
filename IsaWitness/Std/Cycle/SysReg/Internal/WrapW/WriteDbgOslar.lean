/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemEl0UndefinedWrite02
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Defs
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenRun
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenProbe
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysSeedsExc
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysQB
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenHelpers
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenMdselr
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenSecState
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysCacheConfig
import all IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
public import IsaWitness.Std.Model.Regime
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenPre2
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenPre
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysPmuMask
import Lean

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-- At EL0 OSLAR faults in segment zero, before any OS lock update. -/
public theorem ge_oslar_cut {W : Footprint} {sX : State} {ε β : Type} (el : BitVec 2) (t : Int)
    (k : Unit → SailME ε β) :
    GE (ExecInvW W sX) (ExecW sX) (ExecW sX) (ExcTakenDone W sX)
      (monadLift (AArch64_AutoGen_SysRegWrite el 2#2 0#3 1#4 4#3 0#4 t) >>= k) := by
  intro s hs
  have hel : s.regs.PSTATE.EL = 0#2 := ((cycleExecReady_iff s).1 hs.1.1.1).1.user.el0
  have hs0 : AArch64_AutoGen_SysRegWrite__seg0 el 2#2 0#3 1#4 4#3 0#4 t s =
      .error (.User (.Error_Undefined ())) s := by
    unfold AArch64_AutoGen_SysRegWrite__seg0
    have hleaf := Decode.SystemEl0Undefined.OSLAR_EL1_SysRegWrite_749a6107662da2a0_el0 el 2#2 0#3 1#4 4#3 0#4 t s hel
    simp (config := {decide := true}) only [Bool.false_eq_true, ite_false, ite_true]
    simp only [bind, EStateM.bind, pure, EStateM.pure, hleaf]
  have ha : AArch64_AutoGen_SysRegWrite el 2#2 0#3 1#4 4#3 0#4 t s =
      .error (.User (.Error_Undefined ())) s := by
    simp only [AArch64_AutoGen_SysRegWrite, bind, EStateM.bind, hs0]
  simp only [ExceptT.run, liftM, monadLift, MonadLift.monadLift, MonadLiftT.monadLift, ExceptT.lift, ExceptT.mk,
    Functor.map, EStateM.map, bind, ExceptT.bind, ExceptT.bindCont, EStateM.bind, pure, EStateM.pure, ha]
  exact ⟨by simp [AllowedExc, IsUNDEFINED], by simpa [IsExceptionTaken] using hs.1.1⟩

end IsaWitness.Std.Cycle.Proof.SysGen
