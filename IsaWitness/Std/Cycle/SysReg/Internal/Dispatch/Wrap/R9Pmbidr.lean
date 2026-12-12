/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Defs
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenProbe
import all IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
public import IsaWitness.Std.UserView.Decode.SysReg.Internal.MrsReadSelection
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.MrsReadSelection
import IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemEl0UndefinedRead14

/-! D350 (ct-1): at `op0 = 3, op1 = 0, CRn = 9, op2 = 7, CRm = 10` (PMBIDR_EL1) the read dispatcher raises `Undefined` at
EL0, so `AArch64_SysRegRead`'s SPE_PMBIDR post-processing after it is unreachable (lane-c's R0Cut route). -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false

variable {W : Footprint} {sX : State}

set_option maxRecDepth 16000 in
/-- The PMBIDR_EL1 read dispatch never returns normally from a strong state. -/
public theorem read9_pmbidr_noOk (el : BitVec 2) (t : Int) :
    G (ExecInvW W sX) (fun _ => False) (ExecW sX) (ExcTakenDone W sX)
      (AArch64_AutoGen_SysRegRead el 3#2 0#3 9#4 7#3 10#4 t) := fun s hs => by
  rw [IsaWitness.Std.UserView.Decode.MrsDispatch.dispatch_eq,
    show IsaWitness.Std.UserView.Decode.MrsDispatch.selectedHandler 3#2 0#3 9#4 7#3 10#4 =
      some PMBIDR_EL1_SysRegRead_48dfa0662916d0ce from rfl]
  have hel : s.regs.PSTATE.EL = 0#2 := ((cycleExecReady_iff s).1 hs.1.1.1).1.user.el0
  show RunOK2 (fun _ => False) (ExecW sX) (ExcTakenDone W sX)
    (PMBIDR_EL1_SysRegRead_48dfa0662916d0ce el 3#2 0#3 9#4 7#3 10#4 t s)
  rw [IsaWitness.Std.UserView.Decode.SystemEl0Undefined.PMBIDR_EL1_SysRegRead_48dfa0662916d0ce_el0 el 3#2 0#3 9#4 7#3 10#4 t s hel]
  exact ⟨by simp [AllowedExc, IsUNDEFINED], by simpa [IsExceptionTaken] using hs.1.1⟩

end IsaWitness.Std.Cycle.Proof.SysGen
