/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Fetch.Internal.S3ReachCfgTr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.SuccessFrame.Defs
import IsaWitness.ModelIface.Arch.Fetch.Internal.S3ReachBothMem

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std

namespace IsaWitness.ModelIface.Arch.S3ReachCfg
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000

theorem takeExc_noRet (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) :
    Kit.Core.SuccessFrame.NeverReturns (AArch64_TakeException el rec ret off) :=
  S3ReachBoth.takeExc_noRet el rec ret off

theorem abort_noRet (va : BitVec 64) (fault : FaultRecord) :
    Kit.Core.SuccessFrame.NeverReturns (AArch64_Abort va fault) :=
  S3ReachBoth.abort_noRet va fault

theorem a32Abort_noRet (va : BitVec 32) (fault : FaultRecord) :
    Kit.Core.SuccessFrame.NeverReturns (AArch32_Abort va fault) :=
  S3ReachBoth.a32Abort_noRet va fault

theorem abort_cfg (va : BitVec 64) (fault : FaultRecord) :
    IsaWitness.Std.Kit.Core.SuccessFrame.Preserves cfgProj2 (AArch64_Abort va fault) :=
  fun s v t h => (abort_noRet va fault s v t h).elim

theorem a32Abort_cfg (va : BitVec 32) (fault : FaultRecord) :
    IsaWitness.Std.Kit.Core.SuccessFrame.Preserves cfgProj2 (AArch32_Abort va fault) :=
  fun s v t h => (a32Abort_noRet va fault s v t h).elim

theorem memSingleRead_cfg (va : BitVec 64) (size : Nat) (acc : AccessDescriptor) (a : Bool) :
    Kit.Core.SuccessFrame.Preserves cfgProj2 (AArch64_MemSingle_read va size acc a) := by
  intro s v t ok
  exact congrArg Prod.fst (S3ReachBoth.memSingleRead va size acc a s v t ok)

end IsaWitness.ModelIface.Arch.S3ReachCfg
